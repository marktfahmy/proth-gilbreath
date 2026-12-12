#include "common.h"
#include "cpu_ref.h"
#include "gpu_sieve.cuh"
#include "gpu_phase2.cuh"

#include <atomic>
#include <chrono>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <memory>
#include <mutex>
#include <sstream>
#include <string>
#include <thread>
#include <vector>
#include <algorithm>
#include <sys/stat.h>

// ============================================================================
// Ordered 64-bit gap digest kernel (position-sensitive SplitMix64 sum)
// ============================================================================
__global__ void gap_digest_kernel(
    const uint16_t *__restrict__ gaps,
    uint64_t n_gaps,
    uint64_t *__restrict__ out_hash)
{
    uint64_t acc = 0ULL;
    uint64_t idx = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x;
    uint64_t stride = (uint64_t)gridDim.x * blockDim.x;
    uint64_t n4 = n_gaps >> 2;
    const uint2 *gaps4 = reinterpret_cast<const uint2 *>(gaps);
    for (uint64_t v = idx; v < n4; v += stride) {
        uint2 w = __ldg(&gaps4[v]);
        uint64_t i0 = v << 2;
        acc += splitmix64(((i0 + 0ULL) << 16) ^ (uint64_t)(w.x & 0xFFFFu));
        acc += splitmix64(((i0 + 1ULL) << 16) ^ (uint64_t)(w.x >> 16));
        acc += splitmix64(((i0 + 2ULL) << 16) ^ (uint64_t)(w.y & 0xFFFFu));
        acc += splitmix64(((i0 + 3ULL) << 16) ^ (uint64_t)(w.y >> 16));
    }
    uint64_t tail_i = (n4 << 2) + idx;
    if (tail_i < n_gaps) {
        acc += splitmix64((tail_i << 16) ^ (uint64_t)gaps[tail_i]);
    }
    for (int off = 16; off > 0; off >>= 1) {
        acc += __shfl_down_sync(0xFFFFFFFFu, acc, off);
    }
    if ((threadIdx.x & 31u) == 0u) {
        atomicAdd((unsigned long long *)out_hash, (unsigned long long)acc);
    }
}

struct SuperSegResult {
    uint64_t super_id;
    uint64_t core_L;
    uint64_t core_H;
    uint64_t halo_H;
    uint64_t core_primes;
    uint64_t halo_primes;
    uint64_t first_p;
    uint64_t first_seg_last_p;
    uint32_t first_seg_cnt;
    uint64_t core_last_p;
    uint64_t halo_first_p;
    uint64_t halo_last_p;
    uint32_t max_gap;
    uint32_t k_window;
    uint32_t core_max_k;
    uint64_t gap_digest;
    uint32_t unresolved;
    uint32_t overflow;
    int      gpu_id;
    double   wall_ms;
    double   scatter_ms;
    double   sieve_ms;
    double   compact_ms;
    double   phase2_ms;
    uint32_t p2b_active_blocks;
    uint32_t p2_total_blocks;
};

struct SweepConfig {
    uint32_t n_seg = 4096u;           // <= 4096 -> fine=64; <= 8192 -> fine=128
    uint32_t p_priv = 512u;           // Tier 1a private SMEM cutoff
    uint32_t p_cut = 32768u;          // Tier 1b / Tier 3 bucket cutoff
    uint32_t p_med = 500000u;         // Medium-direct / 2-stage coarse cutoff
    uint32_t p2a_s0 = 384u;           // Pass 2A screen depth (256 or 384; auto-256 below 10^11)
    uint32_t seg_bucket_cap = 524288u;// initial uint32_t capacity per segment bucket (auto-grows on overflow)
    uint32_t seg_gap_cap = 160000u;   // max primes per 64-KiB segment (auto-grows on overflow)
    uint32_t max_k_limit = P2_HALO_W; // 4,096
    bool     use_dense_p2 = false;    // switchable dense vs fast 2-pass sparse!
};

struct PinnedScalars {
    uint32_t ovf;
    uint32_t seam_mg;
    uint32_t seam_ovf;
    uint32_t p2a_ovf;
    uint32_t qcnt;
    uint64_t digest;
};

class GpuEngine {
public:
    int gpu_id_;
    SweepConfig cfg_;
    uint32_t fine_log2_ = 6u;
    uint32_t fine_per_coarse_ = 64u;
    uint32_t max_coarse_ = 64u;
    uint32_t coarse_cap_ = 0u;
    uint32_t num_primes_ = 0u;
    uint32_t p_tier1a_begin_ = 0u;
    uint32_t p_tier1a_end_ = 0u;
    uint32_t p_tier1b_end_max_ = 0u;
    uint32_t p_med_end_max_ = 0u;
    uint32_t p_huge_begin_max_ = 0u;
    const std::vector<uint32_t> *base_primes_ptr_ = nullptr;

    PrimeEntry  *d_primes_ = nullptr;
    uint32_t    *d_presieve32_ = nullptr;
    uint32_t    *d_coarse_buf_ = nullptr;
    uint32_t    *d_coarse_counts_ = nullptr;
    uint32_t    *d_work_ctr_ = nullptr;
    uint32_t    *d_seg_buckets_ = nullptr;
    uint32_t    *d_seg_counts_ = nullptr;
    uint32_t    *d_overflow_flag_ = nullptr;
    uint16_t    *d_seg_gaps_ = nullptr;
    SegmentMeta *d_seg_meta_ = nullptr;
    uint64_t    *d_seg_offsets_ = nullptr;
    uint16_t    *d_flat_gaps_ = nullptr;
    uint64_t     flat_gaps_cap_ = 0ULL;
    uint32_t    *d_seam_max_gap_ = nullptr;
    uint32_t    *d_seam_overflow_ = nullptr;
    uint64_t    *d_digest_ = nullptr;

    // Phase 2 buffers (2-pass + dense)
    uint8_t     *d_block_act257_ = nullptr;
    uint32_t    *d_p2b_queue_ = nullptr;
    uint32_t    *d_p2b_qcnt_ = nullptr;
    uint32_t    *d_p2a_ovf_ = nullptr;
    uint32_t     p2_blocks_cap_ = 0u;
    Phase2TileResult *d_tile_results_ = nullptr;
    uint32_t     tile_results_cap_ = 0u;

    std::vector<SegmentMeta> h_seg_meta_;
    std::vector<uint64_t>    h_seg_offsets_;
    std::vector<Phase2TileResult> h_tile_results_;
    PinnedScalars *h_sc_ = nullptr;

    cudaStream_t stream_ = nullptr;

    GpuEngine(int gpu_id, const SweepConfig &cfg,
              const std::vector<uint32_t> &base_primes,
              const WheelTables &wt, const PresieveData &pd)
        : gpu_id_(gpu_id), cfg_(cfg), base_primes_ptr_(&base_primes)
    {
        if (cfg_.n_seg > 8192u) {
            fprintf(stderr, "FATAL: n_seg=%u > 8192 unsupported by 64x128 2-stage scatter\n", cfg_.n_seg);
            exit(1);
        }
        fine_log2_ = (cfg_.n_seg <= 4096u) ? 6u : 7u;
        fine_per_coarse_ = 1u << fine_log2_;
        max_coarse_ = (cfg_.n_seg + fine_per_coarse_ - 1u) >> fine_log2_;

        // Estimate safe initial per-segment and per-coarse capacities (multiple of 4 for uint4!)
        double est_density = (cfg_.p_cut <= 20000u) ? 0.25 :
                             (cfg_.p_cut <= 65536u) ? 0.22 :
                             (cfg_.p_cut <= 200000u) ? 0.17 : 0.15;
        uint32_t est_seg = (uint32_t)((double)SEG_INTS * est_density * 1.35) + 32768u;
        if (cfg_.seg_bucket_cap < est_seg) cfg_.seg_bucket_cap = est_seg;
        cfg_.seg_bucket_cap = (cfg_.seg_bucket_cap + 3u) & ~3u;
        cfg_.seg_gap_cap = (cfg_.seg_gap_cap + 3u) & ~3u;
        double est_coarse_density = (cfg_.p_med <= 250000u) ? 0.15 :
                                    (cfg_.p_med <= 1000000u) ? 0.13 : 0.10;
        coarse_cap_ = (uint32_t)((double)SEG_INTS * fine_per_coarse_ * est_coarse_density * 1.25) + 131072u;
        coarse_cap_ = (coarse_cap_ + 3u) & ~3u;

        CUDA_CHECK(cudaSetDevice(gpu_id_));
        CUDA_CHECK(cudaStreamCreate(&stream_));
        CUDA_CHECK(cudaMallocHost(&h_sc_, sizeof(PinnedScalars)));
        upload_wheel_constants(wt, pd);

        std::vector<PrimeEntry> h_pe;
        h_pe.reserve(base_primes.size());
        for (uint32_t p : base_primes) {
            if (p <= 5u) continue;
            PrimeEntry pe;
            pe.p = p;
            pe.pq_cls = ((p / 30u) << 3) | MOD30_TO_BIT[p % 30u];
            pe.inv = barrett_inv64(p);
            h_pe.push_back(pe);
        }
        num_primes_ = (uint32_t)h_pe.size();

        p_tier1a_begin_ = 0;
        while (p_tier1a_begin_ < num_primes_ && h_pe[p_tier1a_begin_].p <= PRESIEVE_MAX_PRIME)
            p_tier1a_begin_++;
        p_tier1a_end_ = p_tier1a_begin_;
        while (p_tier1a_end_ < num_primes_ && h_pe[p_tier1a_end_].p <= cfg_.p_priv)
            p_tier1a_end_++;
        p_tier1b_end_max_ = p_tier1a_end_;
        while (p_tier1b_end_max_ < num_primes_ && h_pe[p_tier1b_end_max_].p <= cfg_.p_cut)
            p_tier1b_end_max_++;
        p_med_end_max_ = p_tier1b_end_max_;
        while (p_med_end_max_ < num_primes_ && h_pe[p_med_end_max_].p <= cfg_.p_med)
            p_med_end_max_++;
        uint32_t p_huge_thresh = (fine_log2_ == 6u) ? 128000000u : 256000000u;
        p_huge_begin_max_ = p_med_end_max_;
        while (p_huge_begin_max_ < num_primes_ && h_pe[p_huge_begin_max_].p <= p_huge_thresh)
            p_huge_begin_max_++;

        CUDA_CHECK(cudaMalloc(&d_primes_, (size_t)num_primes_ * sizeof(PrimeEntry)));
        CUDA_CHECK(cudaMemcpy(d_primes_, h_pe.data(),
                              (size_t)num_primes_ * sizeof(PrimeEntry), cudaMemcpyHostToDevice));

        CUDA_CHECK(cudaMalloc(&d_presieve32_, pd.flat32.size() * sizeof(uint32_t)));
        CUDA_CHECK(cudaMemcpy(d_presieve32_, pd.flat32.data(),
                              pd.flat32.size() * sizeof(uint32_t), cudaMemcpyHostToDevice));

        CUDA_CHECK(cudaMalloc(&d_coarse_buf_, (size_t)max_coarse_ * (size_t)coarse_cap_ * sizeof(uint32_t)));
        CUDA_CHECK(cudaMalloc(&d_coarse_counts_, (size_t)max_coarse_ * sizeof(uint32_t)));
        CUDA_CHECK(cudaMalloc(&d_work_ctr_, sizeof(uint32_t)));
        CUDA_CHECK(cudaMalloc(&d_seg_buckets_, (size_t)cfg_.n_seg * (size_t)cfg_.seg_bucket_cap * sizeof(uint32_t)));
        CUDA_CHECK(cudaMalloc(&d_seg_counts_, (size_t)cfg_.n_seg * sizeof(uint32_t)));
        CUDA_CHECK(cudaMalloc(&d_overflow_flag_, sizeof(uint32_t)));

        CUDA_CHECK(cudaMalloc(&d_seg_gaps_, (size_t)cfg_.n_seg * (size_t)cfg_.seg_gap_cap * sizeof(uint16_t)));
        CUDA_CHECK(cudaMalloc(&d_seg_meta_, (size_t)cfg_.n_seg * sizeof(SegmentMeta)));
        CUDA_CHECK(cudaMalloc(&d_seg_offsets_, (size_t)(cfg_.n_seg + 1u) * sizeof(uint64_t)));

        flat_gaps_cap_ = (uint64_t)cfg_.n_seg * 110000ULL;
        CUDA_CHECK(cudaMalloc(&d_flat_gaps_, (size_t)flat_gaps_cap_ * sizeof(uint16_t)));

        CUDA_CHECK(cudaMalloc(&d_seam_max_gap_, sizeof(uint32_t)));
        CUDA_CHECK(cudaMalloc(&d_seam_overflow_, sizeof(uint32_t)));
        CUDA_CHECK(cudaMalloc(&d_digest_, sizeof(uint64_t)));

        CUDA_CHECK(cudaMalloc(&d_p2b_qcnt_, sizeof(uint32_t)));
        CUDA_CHECK(cudaMalloc(&d_p2a_ovf_, sizeof(uint32_t)));
        alloc_p2_buffers(flat_gaps_cap_);

        h_seg_meta_.resize(cfg_.n_seg);
        h_seg_offsets_.resize(cfg_.n_seg + 1u);
    }

    ~GpuEngine() {
        cudaSetDevice(gpu_id_);
        cudaFree(d_primes_);
        cudaFree(d_presieve32_);
        cudaFree(d_coarse_buf_);
        cudaFree(d_coarse_counts_);
        cudaFree(d_work_ctr_);
        cudaFree(d_seg_buckets_);
        cudaFree(d_seg_counts_);
        cudaFree(d_overflow_flag_);
        cudaFree(d_seg_gaps_);
        cudaFree(d_seg_meta_);
        cudaFree(d_seg_offsets_);
        cudaFree(d_flat_gaps_);
        cudaFree(d_seam_max_gap_);
        cudaFree(d_seam_overflow_);
        cudaFree(d_digest_);
        cudaFree(d_block_act257_);
        cudaFree(d_p2b_queue_);
        cudaFree(d_p2b_qcnt_);
        cudaFree(d_p2a_ovf_);
        cudaFree(d_tile_results_);
        cudaFreeHost(h_sc_);
        cudaStreamDestroy(stream_);
    }

    void alloc_p2_buffers(uint64_t max_gaps) {
        uint32_t need_b = (uint32_t)((max_gaps + P2B_TILE_OUT - 1ULL) / P2B_TILE_OUT) + 64u;
        if (need_b <= p2_blocks_cap_) return;
        if (d_block_act257_) cudaFree(d_block_act257_);
        if (d_p2b_queue_) cudaFree(d_p2b_queue_);
        if (d_tile_results_) cudaFree(d_tile_results_);
        p2_blocks_cap_ = need_b;
        tile_results_cap_ = need_b;
        CUDA_CHECK(cudaMalloc(&d_block_act257_, (size_t)p2_blocks_cap_ * sizeof(uint8_t)));
        CUDA_CHECK(cudaMalloc(&d_p2b_queue_, (size_t)p2_blocks_cap_ * sizeof(uint32_t)));
        CUDA_CHECK(cudaMalloc(&d_tile_results_, (size_t)tile_results_cap_ * sizeof(Phase2TileResult)));
        h_tile_results_.resize(tile_results_cap_);
    }

    uint32_t active_prime_end(uint64_t H) const {
        if (H <= 49ULL) return 0;
        uint64_t root = (uint64_t)floor(sqrt((double)(H - 1ULL)));
        while ((root + 1ULL) * (root + 1ULL) <= H - 1ULL) root++;
        while (root * root > H - 1ULL) root--;
        const auto &bp = *base_primes_ptr_;
        if (root > bp.back()) {
            fprintf(stderr, "FATAL: sqrt(H-1)=%llu exceeds base_primes max=%u\n",
                    (unsigned long long)root, bp.back());
            exit(1);
        }
        auto it = std::upper_bound(bp.begin(), bp.end(), (uint32_t)root);
        size_t pos = (size_t)(it - bp.begin());
        return (pos <= 3) ? 0u : (uint32_t)(pos - 3);
    }

    void ensure_flat_gaps_cap(uint64_t need) {
        if (need <= flat_gaps_cap_) return;
        CUDA_CHECK(cudaSetDevice(gpu_id_));
        CUDA_CHECK(cudaFree(d_flat_gaps_));
        flat_gaps_cap_ = need + need / 4ULL + 65536ULL;
        CUDA_CHECK(cudaMalloc(&d_flat_gaps_, (size_t)flat_gaps_cap_ * sizeof(uint16_t)));
        alloc_p2_buffers(flat_gaps_cap_);
    }

    SuperSegResult run_super_segment(
        uint64_t super_id,
        uint64_t core_L,
        uint32_t core_segs,
        uint32_t halo_segs,
        uint64_t hard_limit,
        std::vector<uint16_t> *debug_gaps_out = nullptr)
    {
        auto t0 = std::chrono::steady_clock::now();
        CUDA_CHECK(cudaSetDevice(gpu_id_));

        uint32_t total_segs = core_segs + halo_segs;
        uint64_t core_H = core_L + (uint64_t)core_segs * (uint64_t)SEG_INTS;
        if (core_H > hard_limit) core_H = hard_limit;
        uint64_t halo_H = core_L + (uint64_t)total_segs * (uint64_t)SEG_INTS;
        if (halo_H > hard_limit) halo_H = hard_limit;

        uint64_t super_byte_base = core_L / 30ULL;
        uint32_t num_coarse = (total_segs + fine_per_coarse_ - 1u) >> fine_log2_;

        uint32_t p_active_end = active_prime_end(halo_H);
        uint32_t p_t1a_end = std::min(p_tier1a_end_, p_active_end);
        uint32_t p_t1b_end = std::min(p_tier1b_end_max_, p_active_end);
        uint32_t p_med_end = std::min(p_med_end_max_, p_active_end);
        uint32_t p_mid_end = std::min(p_huge_begin_max_, p_active_end);

        // --------------------------------------------------------------------
        // Stage 1: Straggler-Free Medium Direct + Split Mid/Huge 2-Stage Scatter
        //   - Medium primes (P_cut, P_med]: 1-pass strided direct into seg_buckets
        //   - Mid primes    (P_med, P_huge]: dynamic 256-batch cyclic coarse scatter
        //   - Huge primes   (P_huge, sqrt(H)]: lockstep coalesced coarse scatter!
        // --------------------------------------------------------------------
        auto ts0 = std::chrono::steady_clock::now();
        CUDA_CHECK(cudaMemsetAsync(d_seg_counts_, 0, (size_t)total_segs * sizeof(uint32_t), stream_));

        if (p_med_end < p_active_end) {
            while (true) {
                CUDA_CHECK(cudaMemsetAsync(d_coarse_counts_, 0, (size_t)num_coarse * sizeof(uint32_t), stream_));
                CUDA_CHECK(cudaMemsetAsync(d_overflow_flag_, 0, sizeof(uint32_t), stream_));

                if (p_med_end < p_mid_end) {
                    CUDA_CHECK(cudaMemsetAsync(d_work_ctr_, 0, sizeof(uint32_t), stream_));
                    uint32_t n_mid = p_mid_end - p_med_end;
                    uint32_t blocks = std::min((n_mid + 255u) / 256u, 132u * 4u);
                    coarse_scatter_mid_kernel<<<blocks, 256, 0, stream_>>>(
                        d_primes_, p_med_end, p_mid_end,
                        super_byte_base, total_segs, fine_log2_, num_coarse,
                        coarse_cap_, d_work_ctr_, d_coarse_buf_, d_coarse_counts_, d_overflow_flag_);
                }
                if (p_mid_end < p_active_end) {
                    uint32_t n_huge = p_active_end - p_mid_end;
                    uint32_t blocks = std::min((n_huge + 255u) / 256u, 132u * 4u);
                    coarse_scatter_huge_kernel<<<blocks, 256, 0, stream_>>>(
                        d_primes_, p_mid_end, p_active_end,
                        super_byte_base, total_segs, fine_log2_, num_coarse,
                        coarse_cap_, d_coarse_buf_, d_coarse_counts_, d_overflow_flag_);
                }

                CUDA_CHECK(cudaMemcpyAsync(&h_sc_->ovf, d_overflow_flag_, sizeof(uint32_t),
                                           cudaMemcpyDeviceToHost, stream_));
                CUDA_CHECK(cudaStreamSynchronize(stream_));
                if (h_sc_->ovf == 0u) break;
                CUDA_CHECK(cudaFree(d_coarse_buf_));
                coarse_cap_ = (uint32_t)((uint64_t)coarse_cap_ * 3ULL / 2ULL + 131072ULL);
                coarse_cap_ = (coarse_cap_ + 3u) & ~3u;
                fprintf(stderr, "[GPU %d] Growing coarse_cap to %u\n", gpu_id_, coarse_cap_);
                CUDA_CHECK(cudaMalloc(&d_coarse_buf_, (size_t)max_coarse_ * (size_t)coarse_cap_ * sizeof(uint32_t)));
            }
        }

        if (p_t1b_end < p_active_end) {
            // Stage 1b: Medium direct + Fine scatter into Segment Buckets
            while (true) {
                CUDA_CHECK(cudaMemsetAsync(d_seg_counts_, 0, (size_t)total_segs * sizeof(uint32_t), stream_));
                CUDA_CHECK(cudaMemsetAsync(d_overflow_flag_, 0, sizeof(uint32_t), stream_));

                uint32_t ctas_per_coarse = (num_coarse <= 16u) ? 16u : 8u;
                uint32_t grid = num_coarse * ctas_per_coarse;

                if (p_t1b_end < p_med_end) {
                    if (fine_per_coarse_ == 64u) {
                        medium_direct_scatter_kernel<64u, 176u><<<grid, 256, 0, stream_>>>(
                            d_primes_, p_t1b_end, p_med_end, super_byte_base, total_segs,
                            ctas_per_coarse, cfg_.seg_bucket_cap, d_seg_buckets_, d_seg_counts_, d_overflow_flag_);
                    } else {
                        medium_direct_scatter_kernel<128u, 88u><<<grid, 256, 0, stream_>>>(
                            d_primes_, p_t1b_end, p_med_end, super_byte_base, total_segs,
                            ctas_per_coarse, cfg_.seg_bucket_cap, d_seg_buckets_, d_seg_counts_, d_overflow_flag_);
                    }
                }
                if (p_med_end < p_active_end) {
                    if (fine_per_coarse_ == 64u) {
                        fine_scatter_kernel<64u, 176u><<<grid, 256, 0, stream_>>>(
                            d_coarse_buf_, d_coarse_counts_, coarse_cap_, ctas_per_coarse,
                            total_segs, cfg_.seg_bucket_cap, d_seg_buckets_, d_seg_counts_, d_overflow_flag_);
                    } else {
                        fine_scatter_kernel<128u, 88u><<<grid, 256, 0, stream_>>>(
                            d_coarse_buf_, d_coarse_counts_, coarse_cap_, ctas_per_coarse,
                            total_segs, cfg_.seg_bucket_cap, d_seg_buckets_, d_seg_counts_, d_overflow_flag_);
                    }
                }

                CUDA_CHECK(cudaMemcpyAsync(&h_sc_->ovf, d_overflow_flag_, sizeof(uint32_t),
                                           cudaMemcpyDeviceToHost, stream_));
                CUDA_CHECK(cudaStreamSynchronize(stream_));
                if (h_sc_->ovf == 0u) break;
                CUDA_CHECK(cudaFree(d_seg_buckets_));
                cfg_.seg_bucket_cap = (uint32_t)((uint64_t)cfg_.seg_bucket_cap * 3ULL / 2ULL + 32768ULL);
                cfg_.seg_bucket_cap = (cfg_.seg_bucket_cap + 3u) & ~3u;
                fprintf(stderr, "[GPU %d] Growing seg_bucket_cap to %u\n", gpu_id_, cfg_.seg_bucket_cap);
                CUDA_CHECK(cudaMalloc(&d_seg_buckets_, (size_t)cfg_.n_seg * (size_t)cfg_.seg_bucket_cap * sizeof(uint32_t)));
            }
        }
        auto ts1 = std::chrono::steady_clock::now();

        // --------------------------------------------------------------------
        // Stage 2: Race-Free High-Speed SMEM Sieve + Ordered Gap Extraction
        // --------------------------------------------------------------------
        while (true) {
            sieve_and_extract_kernel<<<total_segs, 256, 0, stream_>>>(
                d_presieve32_, d_primes_,
                p_tier1a_begin_, p_t1a_end, p_t1b_end,
                super_byte_base, halo_H,
                d_seg_buckets_, d_seg_counts_, cfg_.seg_bucket_cap,
                cfg_.seg_gap_cap, d_seg_gaps_, d_seg_meta_);

            CUDA_CHECK(cudaMemcpyAsync(h_seg_meta_.data(), d_seg_meta_,
                                       (size_t)total_segs * sizeof(SegmentMeta),
                                       cudaMemcpyDeviceToHost, stream_));
            CUDA_CHECK(cudaStreamSynchronize(stream_));

            bool need_grow = false;
            for (uint32_t s = 0; s < total_segs; s++) {
                if (h_seg_meta_[s].prime_count > cfg_.seg_gap_cap) { need_grow = true; break; }
            }
            if (!need_grow) break;
            CUDA_CHECK(cudaFree(d_seg_gaps_));
            cfg_.seg_gap_cap = (uint32_t)((uint64_t)cfg_.seg_gap_cap * 3ULL / 2ULL + 4096ULL);
            cfg_.seg_gap_cap = (cfg_.seg_gap_cap + 3u) & ~3u;
            CUDA_CHECK(cudaMalloc(&d_seg_gaps_, (size_t)cfg_.n_seg * (size_t)cfg_.seg_gap_cap * sizeof(uint16_t)));
        }
        auto ts2 = std::chrono::steady_clock::now();

        // --------------------------------------------------------------------
        // Stage 3: Stitch & Compact Contiguous Half-Gaps + Digest
        // --------------------------------------------------------------------
        uint64_t total_primes = 0, core_primes = 0, halo_primes = 0;
        uint64_t first_p = 0, core_last_p = 0, halo_first_p = 0, halo_last_p = 0;
        uint32_t max_gap = 0, overflow = 0;

        for (uint32_t s = 0; s < total_segs; s++) {
            h_seg_offsets_[s] = total_primes;
            const auto &m = h_seg_meta_[s];
            total_primes += m.prime_count;
            if (m.max_gap > max_gap) max_gap = m.max_gap;
            overflow |= m.overflow;
            if (s < core_segs) {
                core_primes += m.prime_count;
                if (first_p == 0 && m.first_p != 0) first_p = m.first_p;
                if (m.last_p != 0) core_last_p = m.last_p;
            } else {
                halo_primes += m.prime_count;
                if (halo_first_p == 0 && m.first_p != 0) halo_first_p = m.first_p;
                if (m.last_p != 0) halo_last_p = m.last_p;
            }
        }
        h_seg_offsets_[total_segs] = total_primes;

        uint64_t total_gaps = (total_primes > 0) ? (total_primes - 1ULL) : 0ULL;
        ensure_flat_gaps_cap(total_gaps + 16ULL);

        CUDA_CHECK(cudaMemcpyAsync(d_seg_offsets_, h_seg_offsets_.data(),
                                   (size_t)(total_segs + 1u) * sizeof(uint64_t),
                                   cudaMemcpyHostToDevice, stream_));
        CUDA_CHECK(cudaMemsetAsync(d_seam_max_gap_, 0, sizeof(uint32_t), stream_));
        CUDA_CHECK(cudaMemsetAsync(d_seam_overflow_, 0, sizeof(uint32_t), stream_));
        CUDA_CHECK(cudaMemsetAsync(d_digest_, 0, sizeof(uint64_t), stream_));

        compact_gaps_kernel<<<total_segs, 256, 0, stream_>>>(
            d_seg_gaps_, d_seg_meta_, d_seg_offsets_, total_segs,
            cfg_.seg_gap_cap, d_flat_gaps_, d_seam_max_gap_, d_seam_overflow_);

        uint64_t core_gap_count = (halo_segs > 0 && halo_primes > 0)
                                  ? core_primes
                                  : ((core_primes > 0) ? (core_primes - 1ULL) : 0ULL);
        if (core_gap_count > 0) {
            gap_digest_kernel<<<256, 256, 0, stream_>>>(d_flat_gaps_, core_gap_count, d_digest_);
        }
        CUDA_CHECK(cudaMemcpyAsync(&h_sc_->seam_mg, d_seam_max_gap_, sizeof(uint32_t), cudaMemcpyDeviceToHost, stream_));
        CUDA_CHECK(cudaMemcpyAsync(&h_sc_->seam_ovf, d_seam_overflow_, sizeof(uint32_t), cudaMemcpyDeviceToHost, stream_));
        CUDA_CHECK(cudaMemcpyAsync(&h_sc_->digest, d_digest_, sizeof(uint64_t), cudaMemcpyDeviceToHost, stream_));
        CUDA_CHECK(cudaStreamSynchronize(stream_));
        auto ts3 = std::chrono::steady_clock::now();

        uint32_t h_seam_mg = h_sc_->seam_mg, h_seam_ovf = h_sc_->seam_ovf;
        uint64_t h_digest = h_sc_->digest;
        if (h_seam_mg > max_gap) max_gap = h_seam_mg;
        overflow |= h_seam_ovf;

        if (debug_gaps_out && total_gaps > 0) {
            debug_gaps_out->resize((size_t)total_gaps);
            CUDA_CHECK(cudaMemcpy(debug_gaps_out->data(), d_flat_gaps_,
                                  (size_t)total_gaps * sizeof(uint16_t), cudaMemcpyDeviceToHost));
        }

        // --------------------------------------------------------------------
        // Stage 4: Phase 2 Gilbreath Verification (Fast 2-Pass OR Dense Ref)
        // --------------------------------------------------------------------
        uint32_t k_window_max = 1u;
        uint32_t core_max_k = 1u;
        uint32_t unresolved = 0u;
        uint32_t p2b_active = 0u, p2_tot_b = 0u;

        if (core_gap_count > 0) {
            if (cfg_.use_dense_p2) {
                uint32_t num_tiles = 0u;
                if (halo_segs > 0) {
                    num_tiles = (uint32_t)((core_gap_count + P2_TILE_OUT - 1ULL) / P2_TILE_OUT);
                } else if (total_gaps <= (uint64_t)(P2_HALO_W + P2_S0_DENSE)) {
                    num_tiles = 1u;
                } else {
                    uint64_t eff = total_gaps - (uint64_t)(P2_HALO_W + P2_S0_DENSE);
                    num_tiles = (uint32_t)((eff + P2_TILE_OUT - 1ULL) / P2_TILE_OUT);
                }
                phase2_dense_u16_kernel<<<num_tiles, 256, 0, stream_>>>(
                    d_flat_gaps_, total_gaps, core_gap_count, cfg_.max_k_limit, d_tile_results_);
                CUDA_CHECK(cudaMemcpyAsync(h_tile_results_.data(), d_tile_results_,
                                           (size_t)num_tiles * sizeof(Phase2TileResult),
                                           cudaMemcpyDeviceToHost, stream_));
                CUDA_CHECK(cudaStreamSynchronize(stream_));
                for (uint32_t t = 0; t < num_tiles; t++) {
                    const auto &tr = h_tile_results_[t];
                    if (tr.k_window > k_window_max) k_window_max = tr.k_window;
                    if (tr.core_max_k > core_max_k) core_max_k = tr.core_max_k;
                    unresolved |= tr.unresolved;
                    overflow |= tr.overflow;
                }
            } else {
                // Fast 2-Pass:
                // Pass 2A screens ALL 1,024-prime blocks covering [0, total_gaps)
                // Use S0=256 below 10^11 (exact G even at 10^10=329), S0=384 above (exact G for all X>=10^11!)
                const uint32_t eff_s0 = (core_L < 100000000000ULL) ? 256u : cfg_.p2a_s0;
                uint32_t num_total_blocks = (uint32_t)((total_gaps + P2B_TILE_OUT - 1ULL) / P2B_TILE_OUT);
                uint32_t num_core_blocks = 0u;
                if (halo_segs > 0) {
                    num_core_blocks = (uint32_t)((core_gap_count + P2B_TILE_OUT - 1ULL) / P2B_TILE_OUT);
                } else if (total_gaps <= (uint64_t)(P2_HALO_W + P2B_S0)) {
                    num_core_blocks = 1u;
                } else {
                    uint64_t eff = total_gaps - (uint64_t)(P2_HALO_W + P2B_S0);
                    num_core_blocks = (uint32_t)((eff + P2B_TILE_OUT - 1ULL) / P2B_TILE_OUT);
                }
                p2_tot_b = num_core_blocks;

                CUDA_CHECK(cudaMemsetAsync(d_p2a_ovf_, 0, sizeof(uint32_t), stream_));
                CUDA_CHECK(cudaMemsetAsync(d_p2b_qcnt_, 0, sizeof(uint32_t), stream_));

                // 4 warps/CTA = 8 blocks/CTA (128 threads/CTA, 0 spills!)
                uint32_t p2a_grid = (num_total_blocks + 7u) / 8u;
                if (eff_s0 == 384u) {
                    phase2_pass2a_screen_kernel<384u, 44u><<<p2a_grid, 128, 0, stream_>>>(
                        d_flat_gaps_, total_gaps, num_total_blocks, d_block_act257_, d_p2a_ovf_);
                } else {
                    phase2_pass2a_screen_kernel<256u, 40u><<<p2a_grid, 128, 0, stream_>>>(
                        d_flat_gaps_, total_gaps, num_total_blocks, d_block_act257_, d_p2a_ovf_);
                }

                uint32_t q_grid = (num_core_blocks + 255u) / 256u;
                build_pass2b_queue_kernel<<<q_grid, 256, 0, stream_>>>(
                    d_block_act257_, num_core_blocks, num_total_blocks, d_p2b_queue_, d_p2b_qcnt_);

                CUDA_CHECK(cudaMemcpyAsync(&h_sc_->p2a_ovf, d_p2a_ovf_, sizeof(uint32_t), cudaMemcpyDeviceToHost, stream_));
                CUDA_CHECK(cudaMemcpyAsync(&h_sc_->qcnt, d_p2b_qcnt_, sizeof(uint32_t), cudaMemcpyDeviceToHost, stream_));
                CUDA_CHECK(cudaStreamSynchronize(stream_));
                uint32_t h_p2a_ovf = h_sc_->p2a_ovf, h_qcnt = h_sc_->qcnt;
                overflow |= h_p2a_ovf;
                p2b_active = h_qcnt;

                // All screened-out blocks are certified binary by row (eff_s0 + 1)!
                if (num_core_blocks > h_qcnt) {
                    if (eff_s0 + 1u > k_window_max) k_window_max = eff_s0 + 1u;
                    if (eff_s0 + 1u > core_max_k) core_max_k = eff_s0 + 1u;
                }

                if (h_qcnt > 0u) {
                    phase2_pass2b_sparse256_kernel<<<h_qcnt, 128, 0, stream_>>>(
                        d_flat_gaps_, total_gaps, core_gap_count,
                        d_p2b_queue_, h_qcnt, cfg_.max_k_limit, d_tile_results_);
                    CUDA_CHECK(cudaMemcpyAsync(h_tile_results_.data(), d_tile_results_,
                                               (size_t)h_qcnt * sizeof(Phase2TileResult),
                                               cudaMemcpyDeviceToHost, stream_));
                    CUDA_CHECK(cudaStreamSynchronize(stream_));
                    for (uint32_t t = 0; t < h_qcnt; t++) {
                        const auto &tr = h_tile_results_[t];
                        if (tr.k_window > k_window_max) k_window_max = tr.k_window;
                        if (tr.core_max_k > core_max_k) core_max_k = tr.core_max_k;
                        unresolved |= tr.unresolved;
                        overflow |= tr.overflow;
                    }
                }
            }
        }
        auto ts4 = std::chrono::steady_clock::now();

        SuperSegResult res{};
        res.super_id = super_id;
        res.core_L = core_L;
        res.core_H = core_H;
        res.halo_H = halo_H;
        res.core_primes = core_primes;
        res.halo_primes = halo_primes;
        res.first_p = first_p;
        res.first_seg_last_p = (total_segs > 0) ? h_seg_meta_[0].last_p : 0ULL;
        res.first_seg_cnt = (total_segs > 0) ? h_seg_meta_[0].prime_count : 0u;
        res.core_last_p = core_last_p;
        res.halo_first_p = halo_first_p;
        res.halo_last_p = halo_last_p;
        res.max_gap = max_gap;
        res.k_window = k_window_max;
        res.core_max_k = core_max_k;
        res.gap_digest = h_digest;
        res.unresolved = unresolved;
        res.overflow = overflow;
        res.gpu_id = gpu_id_;
        res.scatter_ms = std::chrono::duration<double, std::milli>(ts1 - ts0).count();
        res.sieve_ms   = std::chrono::duration<double, std::milli>(ts2 - ts1).count();
        res.compact_ms = std::chrono::duration<double, std::milli>(ts3 - ts2).count();
        res.phase2_ms  = std::chrono::duration<double, std::milli>(ts4 - ts3).count();
        res.wall_ms    = std::chrono::duration<double, std::milli>(ts4 - t0).count();
        res.p2b_active_blocks = p2b_active;
        res.p2_total_blocks = p2_tot_b;
        return res;
    }
};

// ============================================================================
// Verification Suite (--test)
// ============================================================================
int run_verification_tests(int gpu_id, uint64_t odlyzko_test_limit) {
    printf("=== Running Exhaustive Verification Suite (Optimized Engine) on GPU %d ===\n", gpu_id);
    WheelTables wt = build_wheel_tables();
    PresieveData pd = build_presieve_tables();

    auto tb0 = std::chrono::steady_clock::now();
    std::vector<uint32_t> base_primes = generate_base_primes(1000004096u);
    auto tb1 = std::chrono::steady_clock::now();
    size_t pi_1e9 = (size_t)(std::upper_bound(base_primes.begin(), base_primes.end(), 1000000000u) - base_primes.begin());
    printf("[PASS] Base primes up to 10^9+4096: pi(10^9) = %zu (expected 50847534) in %.2f s\n",
           pi_1e9, std::chrono::duration<double>(tb1 - tb0).count());
    if (pi_1e9 != 50847534ULL) return 1;

    // Test 2: 2-Stage Sieve + 2-Pass Phase 2 vs CPU Reference across 5 heights (including 1,442 gap & 10^18!)
    // Use n_seg = 128 (> 64!) so BOTH coarse (2 coarse bkts) and fine (64 segs/coarse) paths are exercised!
    SweepConfig cfg;
    cfg.n_seg = 128;
    cfg.p_priv = 512;
    cfg.p_cut = 32768;
    cfg.p_med = 500000;
    cfg.p2a_s0 = 256; // Test S0=256 first on all 5 windows, then verify S0=384 explicitly!
    GpuEngine eng(gpu_id, cfg, base_primes, wt, pd);

    const uint64_t test_starts[] = {
        (uint64_t)SEG_INTS,
        (10000000000000ULL / SEG_INTS) * SEG_INTS,
        (100000000000000000ULL / SEG_INTS) * SEG_INTS,
        (804212830686677669ULL / SEG_INTS - 1ULL) * SEG_INTS,
        (999999900000000000ULL / SEG_INTS) * SEG_INTS
    };
    const char *test_names[] = {"low (~2M)", "~10^13", "~10^17", "1,442-gap (~8.04e17)", "~10^18"};

    for (int ti = 0; ti < 5; ti++) {
        uint64_t L = test_starts[ti];
        uint32_t nseg = (ti == 2) ? 16u : 4u;
        uint64_t H = L + (uint64_t)nseg * SEG_INTS;

        std::vector<uint16_t> gpu_gaps;
        eng.cfg_.use_dense_p2 = false;
        auto res_fast = eng.run_super_segment(ti, L, nseg - 1u, 1u, H, &gpu_gaps);
        eng.cfg_.use_dense_p2 = true;
        auto res_dense = eng.run_super_segment(ti, L, nseg - 1u, 1u, H, nullptr);

        std::vector<uint64_t> cpu_primes;
        cpu_sieve_interval(L, H, base_primes, cpu_primes);
        std::vector<uint16_t> cpu_gaps;
        cpu_gaps.reserve(cpu_primes.size());
        for (size_t i = 0; i + 1 < cpu_primes.size(); i++) {
            cpu_gaps.push_back((uint16_t)((cpu_primes[i + 1] - cpu_primes[i]) >> 1));
        }
        if (gpu_gaps != cpu_gaps) {
            fprintf(stderr, "[FAIL] Sieve mismatch at %s: gpu=%zu vs cpu=%zu\n",
                    test_names[ti], gpu_gaps.size(), cpu_gaps.size());
            return 1;
        }
        if (res_fast.unresolved || res_fast.overflow || res_dense.unresolved || res_dense.overflow) {
            fprintf(stderr, "[FAIL] Unresolved/overflow at %s\n", test_names[ti]);
            return 1;
        }
        auto cpu_res = cpu_gilbreath_dense(cpu_gaps, res_fast.core_primes, 4096u);
        // Note: 2-pass clamps blocks settling <= 257 to 257; any true core G > 257 MUST match CPU exactly!
        // And k_window of the core tiles [0, core+4096) must satisfy core_max_k <= k_window <= cpu_full.k_window.
        if ((cpu_res.core_max_k > 257u && res_fast.core_max_k != cpu_res.core_max_k) ||
            (cpu_res.core_max_k > 257u && (res_fast.k_window < cpu_res.core_max_k || res_fast.k_window > cpu_res.k_window))) {
            fprintf(stderr, "[FAIL] 2-Pass Phase2 mismatch at %s: fast(K=%u,G=%u) vs CPU(K=%u,G=%u)\n",
                    test_names[ti], res_fast.k_window, res_fast.core_max_k,
                    cpu_res.k_window, cpu_res.core_max_k);
            return 1;
        }
        if (res_dense.core_max_k != cpu_res.core_max_k) {
            fprintf(stderr, "[FAIL] Dense GPU mismatch at %s: dense=%u vs CPU=%u\n",
                    test_names[ti], res_dense.core_max_k, cpu_res.core_max_k);
            return 1;
        }
        printf("[PASS] Window %-20s: primes=%zu (exact!), gap=%u | 2pass(K=%u,G=%u, act=%u/%u) | CPU(K=%u,G=%u)\n",
               test_names[ti], cpu_primes.size(), res_fast.max_gap,
               res_fast.k_window, res_fast.core_max_k, res_fast.p2b_active_blocks, res_fast.p2_total_blocks,
               cpu_res.k_window, cpu_res.core_max_k);
        // Also explicitly verify S0=384 Pass 2A screen on windows with G > 385!
        if (cpu_res.core_max_k > 385u) {
            eng.cfg_.use_dense_p2 = false;
            eng.cfg_.p2a_s0 = 384u;
            auto res_384 = eng.run_super_segment(ti + 50, L, nseg - 1u, 1u, H, nullptr);
            eng.cfg_.p2a_s0 = 256u;
            if (res_384.unresolved || res_384.overflow || res_384.core_max_k != cpu_res.core_max_k ||
                res_384.k_window < cpu_res.core_max_k || res_384.k_window > cpu_res.k_window) {
                fprintf(stderr, "[FAIL] S0=384 Phase2 mismatch at %s: 384(K=%u,G=%u) vs CPU(K=%u,G=%u)\n",
                        test_names[ti], res_384.k_window, res_384.core_max_k, cpu_res.k_window, cpu_res.core_max_k);
                return 1;
            }
            printf("       -> S0=384 screen verified exact: K=%u, G=%u (act=%u/%u)\n",
                   res_384.k_window, res_384.core_max_k, res_384.p2b_active_blocks, res_384.p2_total_blocks);
        }
    }

    // Test 2b: Multi-coarse-bucket (128 segments = 2 coarse buckets!) exact sieve check at 10^17
    {
        uint64_t L = (100000000000000000ULL / SEG_INTS) * SEG_INTS;
        uint64_t H = L + 128ULL * SEG_INTS;
        std::vector<uint16_t> gpu_gaps;
        eng.cfg_.use_dense_p2 = false;
        auto r = eng.run_super_segment(99, L, 127u, 1u, H, &gpu_gaps);
        // Spot-check segment 0 and segment 65 (in 2nd coarse bucket!) directly against CPU
        std::vector<uint64_t> cp0, cp65;
        cpu_sieve_interval(L, L + SEG_INTS, base_primes, cp0);
        cpu_sieve_interval(L + 65ULL * SEG_INTS, L + 66ULL * SEG_INTS, base_primes, cp65);
        if (cp0.size() != r.first_seg_cnt || cp0.front() != r.first_p || cp0.back() != r.first_seg_last_p) {
            fprintf(stderr, "[FAIL] 128-seg coarse bucket 0 mismatch!\n");
            return 1;
        }
        // Check segment 65 via eng.h_seg_meta_[65]
        if (cp65.size() != eng.h_seg_meta_[65].prime_count ||
            cp65.front() != eng.h_seg_meta_[65].first_p ||
            cp65.back() != eng.h_seg_meta_[65].last_p) {
            fprintf(stderr, "[FAIL] 128-seg coarse bucket 1 (seg 65) mismatch!\n");
            return 1;
        }
        printf("[PASS] Multi-coarse-bucket (128 segs @ 10^17): seg0 & seg65 exact! (act=%u/%u = %.1f%%)\n",
               r.p2b_active_blocks, r.p2_total_blocks,
               100.0 * r.p2b_active_blocks / std::max(1u, r.p2_total_blocks));
    }

    // Test 3: Row-65 bit-exact + boundary (0,5,3,2) counterexample
    {
        uint64_t L_ce = 100000000015500000ULL, H_ce = L_ce + 1500000ULL;
        std::vector<uint64_t> cp;
        cpu_sieve_interval(L_ce, H_ce, base_primes, cp);
        std::vector<uint16_t> h1;
        for (size_t i = 0; i + 1 < cp.size() && h1.size() < P2_TILE_IN; i++)
            h1.push_back((uint16_t)((cp[i + 1] - cp[i]) >> 1));
        std::vector<uint16_t> cpu_row65;
        auto cpu_r = cpu_gilbreath_dense(h1, P2_TILE_OUT, 4096u, 64, &cpu_row65);

        uint16_t *d_h1, *d_r65; Phase2TileResult *d_tr;
        CUDA_CHECK(cudaMalloc(&d_h1, h1.size() * 2));
        CUDA_CHECK(cudaMalloc(&d_r65, cpu_row65.size() * 2));
        CUDA_CHECK(cudaMalloc(&d_tr, sizeof(Phase2TileResult)));
        CUDA_CHECK(cudaMemcpy(d_h1, h1.data(), h1.size() * 2, cudaMemcpyHostToDevice));
        phase2_half2_sparse64_kernel<<<1, 256>>>(d_h1, h1.size(), P2_TILE_OUT, 4096u, d_tr, d_r65);
        CUDA_CHECK(cudaDeviceSynchronize());
        std::vector<uint16_t> gpu_row65(cpu_row65.size());
        Phase2TileResult h_sp{};
        CUDA_CHECK(cudaMemcpy(gpu_row65.data(), d_r65, cpu_row65.size() * 2, cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(&h_sp, d_tr, sizeof(Phase2TileResult), cudaMemcpyDeviceToHost));
        cudaFree(d_h1); cudaFree(d_r65); cudaFree(d_tr);
        if (gpu_row65 != cpu_row65 || h_sp.k_window != cpu_r.k_window) {
            fprintf(stderr, "[FAIL] Row-65 / (0,5,3,2) test failed!\n");
            return 1;
        }
        printf("[PASS] Row-65 bit-exact + boundary (0,5,3,2) verified: K=%u\n", h_sp.k_window);
    }

    // Test 4: End-to-end contiguous verification up to odlyzko_test_limit (10^10 or 10^13!)
    {
        printf("\n--- End-to-End Contiguous Verification [2, %llu] ---\n",
               (unsigned long long)odlyzko_test_limit);
        SweepConfig sc;
        sc.n_seg = 4096;
        sc.p_priv = 512;
        sc.p_cut = 32768;
        sc.p_med = 500000;
        sc.p2a_s0 = 384;
        GpuEngine eng_full(gpu_id, sc, base_primes, wt, pd);

        std::vector<uint64_t> init_primes;
        cpu_sieve_interval(2ULL, 2ULL * SEG_INTS, base_primes, init_primes);
        size_t cpu_core_cnt = 0;
        while (cpu_core_cnt < init_primes.size() && init_primes[cpu_core_cnt] < SEG_INTS) cpu_core_cnt++;
        if (!cpu_verify_first_column(init_primes, 4096u)) return 1;
        std::vector<uint16_t> init_h1;
        for (size_t i = 1; i + 1 < init_primes.size(); i++)
            init_h1.push_back((uint16_t)((init_primes[i + 1] - init_primes[i]) >> 1));
        auto cpu_init_res = cpu_gilbreath_dense(init_h1, cpu_core_cnt - 1, 4096u);

        uint64_t total_primes = cpu_core_cnt;
        uint32_t global_K = cpu_init_res.k_window, global_G = cpu_init_res.core_max_k;
        uint32_t global_mg = cpu_init_res.max_gap;
        uint64_t prev_hf = init_primes[cpu_core_cnt], prev_hl = init_primes.back();
        uint64_t prev_hc = init_primes.size() - cpu_core_cnt;

        uint64_t cur_L = SEG_INTS, sid = 0;
        auto t0 = std::chrono::steady_clock::now();
        while (cur_L < odlyzko_test_limit) {
            uint64_t rem = odlyzko_test_limit - cur_L;
            uint32_t max_c = sc.n_seg - 1u;
            uint64_t need = (rem + SEG_INTS - 1ULL) / SEG_INTS;
            uint32_t csegs = (need < max_c) ? (uint32_t)need : max_c;
            uint32_t hsegs = (cur_L + (uint64_t)csegs * SEG_INTS < odlyzko_test_limit) ? 1u : 0u;
            auto r = eng_full.run_super_segment(sid++, cur_L, csegs, hsegs, odlyzko_test_limit);
            if (r.unresolved || r.overflow || r.first_p != prev_hf ||
                r.first_seg_last_p != prev_hl || r.first_seg_cnt != prev_hc) {
                fprintf(stderr, "[FAIL] Seam/error at L=%llu!\n", (unsigned long long)cur_L);
                return 1;
            }
            total_primes += r.core_primes;
            if (r.k_window > global_K) global_K = r.k_window;
            if (r.core_max_k > global_G) global_G = r.core_max_k;
            if (r.max_gap > global_mg) global_mg = r.max_gap;
            if (hsegs > 0) {
                prev_hf = r.halo_first_p; prev_hl = r.halo_last_p; prev_hc = r.halo_primes;
            }
            cur_L = r.core_H;
        }
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        printf("[DONE] [2, %llu]: pi=%llu, G=%u, K=%u, max_gap=%u in %.2f s (%.3f T ints/s)\n",
               (unsigned long long)odlyzko_test_limit, (unsigned long long)total_primes,
               global_G, global_K, global_mg, sec, (double)odlyzko_test_limit / sec / 1e12);
        if (odlyzko_test_limit == 10000000000000ULL) {
            if (total_primes != 346065536839ULL || global_G != 635u) {
                fprintf(stderr, "[FAIL] 10^13 mismatch!\n");
                return 1;
            }
            printf("[PASS] EXACT Odlyzko 1993 record match at 10^13: pi=346,065,536,839, G=635!\n");
        }
    }
    printf("=== ALL VERIFICATION TESTS PASSED! ===\n");
    return 0;
}

// ============================================================================
// Benchmark Suite (--bench)
// ============================================================================
int run_benchmark(const std::vector<int> &gpus) {
    printf("=== Benchmarking Optimized Engine on %zu GPU(s) ===\n", gpus.size());
    WheelTables wt = build_wheel_tables();
    PresieveData pd = build_presieve_tables();
    auto tb0 = std::chrono::steady_clock::now();
    std::vector<uint32_t> base_primes = generate_base_primes(1000004096u);
    printf("Generated pi(10^9+4096)=%zu base primes in %.2f s\n",
           base_primes.size(),
           std::chrono::duration<double>(std::chrono::steady_clock::now() - tb0).count());

    uint64_t h17 = (100000000000000000ULL / SEG_INTS) * SEG_INTS;
    printf("\n--- Parameter Sweep on GPU %d at height 10^17 (N_SEG=4096, ~8.05B ints) ---\n", gpus[0]);
    const uint32_t pcuts[]  = {32768u, 65536u, 98304u, 131072u, 196608u};
    const uint32_t pprivs[] = {256u, 512u};
    double best_rate = 0.0;
    uint32_t best_pcut = 65536u, best_ppriv = 256u, best_pmed = 500000u;

    for (uint32_t pc : pcuts) {
        for (uint32_t pp : pprivs) {
            SweepConfig sc;
            sc.n_seg = 4096;
            sc.p_priv = pp;
            sc.p_cut = pc;
            sc.p_med = best_pmed;
            sc.seg_gap_cap = 100000;
            GpuEngine eng(gpus[0], sc, base_primes, wt, pd);
            eng.run_super_segment(0, h17, sc.n_seg - 1u, 1u, h17 + (uint64_t)sc.n_seg * SEG_INTS);
            auto t0 = std::chrono::steady_clock::now();
            auto r1 = eng.run_super_segment(1, h17 + (uint64_t)(sc.n_seg - 1u) * SEG_INTS,
                                            sc.n_seg - 1u, 1u, h17 + (uint64_t)(2 * sc.n_seg) * SEG_INTS);
            auto r2 = eng.run_super_segment(2, h17 + (uint64_t)(2 * (sc.n_seg - 1u)) * SEG_INTS,
                                            sc.n_seg - 1u, 1u, h17 + (uint64_t)(3 * sc.n_seg) * SEG_INTS);
            double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            double rate = 2.0 * (double)(sc.n_seg - 1u) * SEG_INTS / sec / 1e12;
            printf("  P_cut=%6u, P_priv=%4u: %.3f T ints/s/card  (scatter=%5.1fms sieve=%5.1fms compact=%4.1fms p2=%4.1fms total=%5.1fms | p2b=%.1f%%)\n",
                   pc, pp, rate,
                   0.5 * (r1.scatter_ms + r2.scatter_ms),
                   0.5 * (r1.sieve_ms + r2.sieve_ms),
                   0.5 * (r1.compact_ms + r2.compact_ms),
                   0.5 * (r1.phase2_ms + r2.phase2_ms),
                   0.5 * (r1.wall_ms + r2.wall_ms),
                   100.0 * r1.p2b_active_blocks / std::max(1u, r1.p2_total_blocks));
            fflush(stdout);
            if (rate > best_rate) { best_rate = rate; best_pcut = pc; best_ppriv = pp; }
        }
    }
    printf("\n--- P_med Sweep on GPU %d at height 10^17 (P_cut=%u, P_priv=%u) ---\n", gpus[0], best_pcut, best_ppriv);
    for (uint32_t pm : {250000u, 500000u, 1000000u}) {
        SweepConfig sc;
        sc.n_seg = 4096;
        sc.p_priv = best_ppriv;
        sc.p_cut = best_pcut;
        sc.p_med = pm;
        sc.seg_gap_cap = 100000;
        GpuEngine eng(gpus[0], sc, base_primes, wt, pd);
        eng.run_super_segment(0, h17, sc.n_seg - 1u, 1u, h17 + (uint64_t)sc.n_seg * SEG_INTS);
        auto t0 = std::chrono::steady_clock::now();
        auto r1 = eng.run_super_segment(1, h17 + (uint64_t)(sc.n_seg - 1u) * SEG_INTS,
                                        sc.n_seg - 1u, 1u, h17 + (uint64_t)(2 * sc.n_seg) * SEG_INTS);
        auto r2 = eng.run_super_segment(2, h17 + (uint64_t)(2 * (sc.n_seg - 1u)) * SEG_INTS,
                                        sc.n_seg - 1u, 1u, h17 + (uint64_t)(3 * sc.n_seg) * SEG_INTS);
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        double rate = 2.0 * (double)(sc.n_seg - 1u) * SEG_INTS / sec / 1e12;
        printf("  P_med=%8u: %.3f T ints/s/card  (scatter=%5.1fms sieve=%5.1fms compact=%4.1fms p2=%4.1fms total=%5.1fms)\n",
               pm, rate,
               0.5 * (r1.scatter_ms + r2.scatter_ms),
               0.5 * (r1.sieve_ms + r2.sieve_ms),
               0.5 * (r1.compact_ms + r2.compact_ms),
               0.5 * (r1.phase2_ms + r2.phase2_ms),
               0.5 * (r1.wall_ms + r2.wall_ms));
        fflush(stdout);
        if (rate > best_rate) { best_rate = rate; best_pmed = pm; }
    }
    printf("Best params at 10^17: P_cut=%u, P_priv=%u, P_med=%u (%.3f T ints/s/card)\n",
           best_pcut, best_ppriv, best_pmed, best_rate);
    fflush(stdout);

    const uint64_t heights[] = {
        10000000000000ULL, 1000000000000000ULL, 10000000000000000ULL,
        100000000000000000ULL, 500000000000000000ULL, 950000000000000000ULL
    };
    const char *hnames[] = {"10^13", "10^15", "10^16", "10^17", "5e17", "10^18"};

    uint32_t best_nseg = 4096u;
    double best_nseg_rate17 = 0.0;
    for (uint32_t nseg : {4096u, 8192u}) {
        printf("\n[N_SEG = %u (%.2fB ints/super-seg), P_cut=%u, P_priv=%u, P_med=%u]\n",
               nseg, (double)(nseg - 1u) * SEG_INTS / 1e9, best_pcut, best_ppriv, best_pmed);
        SweepConfig sc;
        sc.n_seg = nseg;
        sc.p_priv = best_ppriv;
        sc.p_cut = best_pcut;
        sc.p_med = best_pmed;
        sc.seg_gap_cap = 100000;
        GpuEngine eng(gpus[0], sc, base_primes, wt, pd);

        for (int hi = 0; hi < 6; hi++) {
            uint64_t L = (heights[hi] / SEG_INTS) * SEG_INTS;
            eng.run_super_segment(0, L, nseg - 1u, 1u, L + (uint64_t)nseg * SEG_INTS);
            auto t0 = std::chrono::steady_clock::now();
            auto r = eng.run_super_segment(1, L + (uint64_t)(nseg - 1u) * SEG_INTS,
                                           nseg - 1u, 1u, L + (uint64_t)(2 * nseg) * SEG_INTS);
            double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            double rate = (double)(nseg - 1u) * SEG_INTS / sec / 1e12;
            printf("  Height %-6s: %.3f T ints/s/card | scatter=%5.1fms sieve=%5.1fms compact=%4.1fms p2=%4.1fms | K=%u G=%u\n",
                   hnames[hi], rate, r.scatter_ms, r.sieve_ms, r.compact_ms, r.phase2_ms, r.k_window, r.core_max_k);
            fflush(stdout);
            if (hi == 3 && rate > best_nseg_rate17) { best_nseg_rate17 = rate; best_nseg = nseg; }
        }
    }

    if (gpus.size() >= 2) {
        printf("\n--- Simultaneous %zu-GPU Scaling Check at 10^17 & 10^18 (N_SEG=%u) ---\n", gpus.size(), best_nseg);
        SweepConfig sc;
        sc.n_seg = best_nseg;
        sc.p_priv = best_ppriv;
        sc.p_cut = best_pcut;
        sc.p_med = best_pmed;
        sc.seg_gap_cap = 100000;
        std::vector<std::unique_ptr<GpuEngine>> engs;
        for (int g : gpus) engs.emplace_back(new GpuEngine(g, sc, base_primes, wt, pd));
        for (int hm = 0; hm < 2; hm++) {
            uint64_t hbase = (hm == 0) ? h17 : ((950000000000000000ULL / SEG_INTS) * SEG_INTS);
            std::vector<std::thread> ths;
            for (size_t gi = 0; gi < gpus.size(); gi++) {
                ths.emplace_back([&, gi]() {
                    uint64_t L = hbase + (uint64_t)gi * (uint64_t)(sc.n_seg - 1u) * SEG_INTS;
                    engs[gi]->run_super_segment(0, L, sc.n_seg - 1u, 1u, L + (uint64_t)sc.n_seg * SEG_INTS);
                });
            }
            for (auto &t : ths) t.join();
            ths.clear();

            auto t0 = std::chrono::steady_clock::now();
            const int REPS = (best_nseg == 8192u) ? 4 : 8;
            for (size_t gi = 0; gi < gpus.size(); gi++) {
                ths.emplace_back([&, gi]() {
                    for (int r = 0; r < REPS; r++) {
                        uint64_t L = hbase + (uint64_t)(gi * REPS + r + 4) * (uint64_t)(sc.n_seg - 1u) * SEG_INTS;
                        engs[gi]->run_super_segment(r, L, sc.n_seg - 1u, 1u, L + (uint64_t)sc.n_seg * SEG_INTS);
                    }
                });
            }
            for (auto &t : ths) t.join();
            double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            double total_ints = (double)gpus.size() * REPS * (double)(sc.n_seg - 1u) * (double)SEG_INTS;
            double agg_T = total_ints / sec / 1e12;
            printf("  @%s %zu GPUs aggregate: %.3f T ints/s (%.3f T ints/s/card)\n",
                   hm == 0 ? "10^17" : "10^18", gpus.size(), agg_T, agg_T / (double)gpus.size());
            if (hm == 0) {
                printf("    Projected 2-GPU wall-clock to 10^17: %.1f hours (%.2f days)\n",
                       1e17 / (agg_T * 1e12) / 3600.0, 1e17 / (agg_T * 1e12) / 86400.0);
            } else {
                printf("    Projected 2-GPU wall-clock to 10^18: %.1f hours (%.2f days)\n",
                       1e18 / (agg_T * 1e12) / 3600.0, 1e18 / (agg_T * 1e12) / 86400.0);
            }
            fflush(stdout);
        }
    }
    return 0;
}

// ============================================================================
// Exact Known Prime Counts for Live Milestone Cross-Checks (OEIS A006880)
// ============================================================================
struct MilestoneSpec {
    uint64_t X;
    uint64_t expected_pi;
    uint32_t expected_G;
    const char *label;
};
static const MilestoneSpec MILESTONES[] = {
    {10000000000ULL,          455052511ULL,             329u, "10^10 (Odlyzko)"},
    {100000000000ULL,         4118054813ULL,            417u, "10^11 (Odlyzko)"},
    {1000000000000ULL,        37607912018ULL,           481u, "10^12 (Odlyzko)"},
    {10000000000000ULL,       346065536839ULL,          635u, "10^13 (Odlyzko 1993)"},
    {100000000000000ULL,      3204941750802ULL,           0u, "10^14 (Plouffe 2025)"},
    {1000000000000000ULL,     29844570422669ULL,        800u, "10^15 (Colonna 2026)"},
    {10000000000000000ULL,    279238341033925ULL,         0u, "10^16 (NEW RECORD)"},
    {100000000000000000ULL,   2623557157654233ULL,        0u, "10^17 (TARGET)"},
    {1000000000000000000ULL,  24739954287740860ULL,       0u, "10^18 (EXTENDED)"}
};

int run_sweep(const std::vector<int> &gpus, uint64_t limit,
              const SweepConfig &cfg, const std::string &ckpt_dir,
              uint32_t cpu_spot_every)
{
    mkdir(ckpt_dir.c_str(), 0755);
    std::string blocks_path = ckpt_dir + "/blocks.tsv";
    std::string milestones_path = ckpt_dir + "/milestones.log";

    printf("====================================================================\n");
    printf("Gilbreath Conjecture Rigorous GPU Verification Sweep\n");
    printf("  Target limit : %llu (%.2e)\n", (unsigned long long)limit, (double)limit);
    printf("  GPUs         : ");
    for (size_t i = 0; i < gpus.size(); i++) printf("%d%s", gpus[i], i + 1 < gpus.size() ? "," : "\n");
    printf("  Config       : N_SEG=%u (%.2fB ints/super), P_priv=%u, P_cut=%u, P_med=%u, P2=%s\n",
           cfg.n_seg, (double)(cfg.n_seg - 1u) * SEG_INTS / 1e9,
           cfg.p_priv, cfg.p_cut, cfg.p_med, cfg.use_dense_p2 ? "dense_u16" : "half2_2pass_sparse256");
    printf("  Checkpoint   : %s\n", ckpt_dir.c_str());
    printf("====================================================================\n");
    fflush(stdout);

    uint64_t root_limit = (uint64_t)floor(sqrt((double)(limit - 1ULL)));
    while ((root_limit + 1ULL) * (root_limit + 1ULL) <= limit - 1ULL) root_limit++;
    while (root_limit * root_limit > limit - 1ULL) root_limit--;

    auto tb0 = std::chrono::steady_clock::now();
    std::vector<uint32_t> base_primes = generate_base_primes((uint32_t)(root_limit + 4096ULL));
    printf("Generated pi(%llu+4096) = %zu base primes in %.2f s\n",
           (unsigned long long)root_limit, base_primes.size(),
           std::chrono::duration<double>(std::chrono::steady_clock::now() - tb0).count());
    fflush(stdout);

    WheelTables wt = build_wheel_tables();
    PresieveData pd = build_presieve_tables();

    std::vector<uint64_t> init_primes;
    cpu_sieve_interval(2ULL, 2ULL * SEG_INTS, base_primes, init_primes);
    size_t cpu_core_cnt = 0;
    while (cpu_core_cnt < init_primes.size() && init_primes[cpu_core_cnt] < SEG_INTS) cpu_core_cnt++;
    if (!cpu_verify_first_column(init_primes, P2_HALO_W)) {
        fprintf(stderr, "FATAL: Direct first-column verification d_j(1)==1 FAILED!\n");
        return 1;
    }
    std::vector<uint16_t> init_h1;
    for (size_t i = 1; i + 1 < init_primes.size(); i++)
        init_h1.push_back((uint16_t)((init_primes[i + 1] - init_primes[i]) >> 1));
    auto cpu_init_res = cpu_gilbreath_dense(init_h1, cpu_core_cnt - 1, P2_HALO_W);
    if (!cpu_init_res.settled) return 1;
    printf("[CPU INIT] Verified [2, %u): %zu primes, d_j(1)=1 for 1<=j<=%u, K=%u, G=%u, max_gap=%u\n",
           SEG_INTS, cpu_core_cnt, P2_HALO_W, cpu_init_res.k_window,
           cpu_init_res.core_max_k, cpu_init_res.max_gap);
    fflush(stdout);

    struct TaskSpec { uint64_t super_id, core_L; uint32_t core_segs, halo_segs; };
    std::vector<TaskSpec> tasks;
    uint64_t core_span = (uint64_t)(cfg.n_seg - 1u) * (uint64_t)SEG_INTS;
    {
        uint64_t L = SEG_INTS, sid = 0;
        while (L < limit) {
            uint64_t rem = limit - L;
            uint32_t csegs = (rem >= core_span) ? (cfg.n_seg - 1u) : (uint32_t)((rem + SEG_INTS - 1ULL) / SEG_INTS);
            uint32_t hsegs = (L + (uint64_t)csegs * SEG_INTS < limit) ? 1u : 0u;
            tasks.push_back({sid++, L, csegs, hsegs});
            L += (uint64_t)csegs * SEG_INTS;
        }
    }
    printf("Scheduled %zu super-segments total to reach %llu\n", tasks.size(), (unsigned long long)limit);

    std::map<uint64_t, SuperSegResult> completed;
    {
        std::ifstream fin(blocks_path);
        std::string line;
        size_t skipped_partial = 0;
        while (std::getline(fin, line)) {
            if (line.empty() || line[0] == '#') continue;
            std::istringstream iss(line);
            SuperSegResult r{};
            std::string dig_hex;
            if (iss >> r.super_id >> r.core_L >> r.core_H >> r.halo_H
                    >> r.core_primes >> r.halo_primes
                    >> r.first_p >> r.first_seg_last_p >> r.first_seg_cnt
                    >> r.core_last_p >> r.halo_first_p >> r.halo_last_p
                    >> r.max_gap >> r.k_window >> r.core_max_k
                    >> dig_hex >> r.unresolved >> r.overflow >> r.gpu_id >> r.wall_ms) {
                r.gap_digest = std::stoull(dig_hex, nullptr, 16);
                if (r.unresolved == 0 && r.overflow == 0 && r.super_id < tasks.size()) {
                    const auto &ts = tasks[r.super_id];
                    uint64_t exp_core_H = std::min(limit, ts.core_L + (uint64_t)ts.core_segs * SEG_INTS);
                    uint64_t exp_halo_H = std::min(limit, ts.core_L + (uint64_t)(ts.core_segs + ts.halo_segs) * SEG_INTS);
                    if (r.core_L == ts.core_L && r.core_H == exp_core_H && r.halo_H == exp_halo_H) {
                        completed[r.super_id] = r;
                    } else {
                        skipped_partial++;
                    }
                }
            }
        }
        if (!completed.empty() || skipped_partial > 0) {
            printf("[RESUME] Loaded %zu matching super-segments from %s (skipped %zu partial/extended boundary blocks for recomputation)\n",
                   completed.size(), blocks_path.c_str(), skipped_partial);
        }
    }

    bool write_header = completed.empty();
    std::ofstream fout_blocks(blocks_path, std::ios::app);
    if (write_header) {
        fout_blocks << "# super_id core_L core_H halo_H core_primes halo_primes "
                    << "first_p first_seg_last_p first_seg_cnt core_last_p halo_first_p halo_last_p "
                    << "max_gap k_window core_max_k gap_digest unresolved overflow gpu_id wall_ms\n";
        fout_blocks.flush();
    }
    std::ofstream fout_mile(milestones_path, std::ios::app);

    std::mutex mtx;
    uint64_t frontier_sid = 0, frontier_primes = cpu_core_cnt, frontier_H = SEG_INTS;
    uint32_t global_K = cpu_init_res.k_window, global_G = cpu_init_res.core_max_k;
    uint32_t global_max_gap = cpu_init_res.max_gap;
    uint64_t prev_halo_first = init_primes[cpu_core_cnt], prev_halo_last = init_primes.back();
    uint64_t prev_halo_cnt = init_primes.size() - cpu_core_cnt;
    size_t   next_milestone_idx = 0;
    uint64_t newly_completed_ints = 0;
    auto     sweep_t0 = std::chrono::steady_clock::now();
    std::atomic<bool> fatal_error{false};

    auto advance_frontier = [&]() {
        while (frontier_sid < tasks.size()) {
            auto it = completed.find(frontier_sid);
            if (it == completed.end()) break;
            const SuperSegResult &r = it->second;

            if (r.core_L != frontier_H || r.first_p != prev_halo_first ||
                r.first_seg_last_p != prev_halo_last || r.first_seg_cnt != prev_halo_cnt) {
                fprintf(stderr, "FATAL SEAM MISMATCH at super_id=%llu L=%llu!\n",
                        (unsigned long long)r.super_id, (unsigned long long)r.core_L);
                fatal_error.store(true);
                return;
            }
            if (r.unresolved || r.overflow) {
                fprintf(stderr, "FATAL: super_id=%llu unresolved=%u overflow=%u!\n",
                        (unsigned long long)r.super_id, r.unresolved, r.overflow);
                fatal_error.store(true);
                return;
            }

            while (next_milestone_idx < sizeof(MILESTONES) / sizeof(MILESTONES[0]) &&
                   MILESTONES[next_milestone_idx].X <= r.core_H) {
                const auto &ms = MILESTONES[next_milestone_idx];
                double elapsed_h = std::chrono::duration<double>(
                    std::chrono::steady_clock::now() - sweep_t0).count() / 3600.0;
                uint32_t g_at_m = std::max(global_G, r.core_max_k);
                uint32_t k_at_m = std::max(global_K, r.k_window);
                printf("\n*** MILESTONE PASSED: %s (X = %llu) ***\n"
                       "    Verified frontier H = %llu | cum_pi(H) = %llu (expected pi(X) = %llu)\n"
                       "    global_G <= %u (expected: %u) | global_K = %u | max_gap = %u | elapsed = %.3f h\n\n",
                       ms.label, (unsigned long long)ms.X,
                       (unsigned long long)r.core_H,
                       (unsigned long long)(frontier_primes + r.core_primes),
                       (unsigned long long)ms.expected_pi,
                       g_at_m, ms.expected_G, k_at_m, std::max(global_max_gap, r.max_gap),
                       elapsed_h);
                fflush(stdout);
                fout_mile << "MILESTONE " << ms.label << " X=" << ms.X
                          << " frontier_H=" << r.core_H
                          << " cum_pi_H=" << (frontier_primes + r.core_primes)
                          << " expected_pi_X=" << ms.expected_pi
                          << " global_G=" << g_at_m << " global_K=" << k_at_m
                          << " max_gap=" << std::max(global_max_gap, r.max_gap)
                          << " elapsed_h=" << std::fixed << std::setprecision(4) << elapsed_h << "\n";
                fout_mile.flush();
                next_milestone_idx++;
            }

            frontier_primes += r.core_primes;
            frontier_H = r.core_H;
            if (r.k_window > global_K) global_K = r.k_window;
            if (r.core_max_k > global_G) global_G = r.core_max_k;
            if (r.max_gap > global_max_gap) global_max_gap = r.max_gap;

            if (r.halo_H > r.core_H) {
                if (r.halo_primes < global_K) {
                    fprintf(stderr, "FATAL: Halo primes %llu < global_K %u!\n",
                            (unsigned long long)r.halo_primes, global_K);
                    fatal_error.store(true);
                    return;
                }
                prev_halo_first = r.halo_first_p;
                prev_halo_last  = r.halo_last_p;
                prev_halo_cnt   = r.halo_primes;
            }
            completed.erase(it);
            frontier_sid++;
        }
    };

    advance_frontier();
    if (fatal_error.load()) return 1;
    printf("[FRONTIER] Starting monotonic dispatch from super_id=%llu (H=%llu, pi=%llu, G=%u, K=%u)\n",
           (unsigned long long)frontier_sid, (unsigned long long)frontier_H,
           (unsigned long long)frontier_primes, global_G, global_K);
    fflush(stdout);

    std::vector<size_t> pending_idx;
    for (size_t i = frontier_sid; i < tasks.size(); i++) {
        if (completed.find(tasks[i].super_id) == completed.end()) pending_idx.push_back(i);
    }
    std::atomic<size_t> next_job{0};
    sweep_t0 = std::chrono::steady_clock::now();

    std::vector<std::thread> workers;
    for (int gpu_id : gpus) {
        workers.emplace_back([&, gpu_id]() {
            GpuEngine eng(gpu_id, cfg, base_primes, wt, pd);
            while (!fatal_error.load()) {
                size_t qi = next_job.fetch_add(1);
                if (qi >= pending_idx.size()) break;
                const TaskSpec &ts = tasks[pending_idx[qi]];

                auto r = eng.run_super_segment(ts.super_id, ts.core_L, ts.core_segs, ts.halo_segs, limit);

                if (cpu_spot_every > 0 && (ts.super_id % cpu_spot_every == 0)) {
                    std::vector<uint64_t> spot_p;
                    uint64_t seg0_H = std::min(limit, ts.core_L + (uint64_t)SEG_INTS);
                    cpu_sieve_interval(ts.core_L, seg0_H, base_primes, spot_p);
                    if (spot_p.size() != r.first_seg_cnt ||
                        (!spot_p.empty() && (spot_p.front() != r.first_p || spot_p.back() != r.first_seg_last_p))) {
                        fprintf(stderr, "FATAL CPU SPOT-CHECK MISMATCH on GPU %d super_id=%llu!\n",
                                gpu_id, (unsigned long long)ts.super_id);
                        fatal_error.store(true);
                        break;
                    }
                }

                std::lock_guard<std::mutex> lk(mtx);
                if (fatal_error.load()) break;

                fout_blocks << r.super_id << '\t' << r.core_L << '\t' << r.core_H << '\t' << r.halo_H << '\t'
                            << r.core_primes << '\t' << r.halo_primes << '\t'
                            << r.first_p << '\t' << r.first_seg_last_p << '\t' << r.first_seg_cnt << '\t'
                            << r.core_last_p << '\t' << r.halo_first_p << '\t' << r.halo_last_p << '\t'
                            << r.max_gap << '\t' << r.k_window << '\t' << r.core_max_k << '\t'
                            << std::hex << std::setw(16) << std::setfill('0') << r.gap_digest << std::dec << '\t'
                            << r.unresolved << '\t' << r.overflow << '\t' << r.gpu_id << '\t'
                            << std::fixed << std::setprecision(2) << r.wall_ms << '\n';
                fout_blocks.flush();

                completed[r.super_id] = r;
                newly_completed_ints += (r.core_H - r.core_L);
                advance_frontier();

                if (r.super_id % 10 == 0 || frontier_sid == tasks.size()) {
                    double elapsed_s = std::chrono::duration<double>(
                        std::chrono::steady_clock::now() - sweep_t0).count();
                    double rate_T = (double)newly_completed_ints / elapsed_s / 1e12;
                    double pct = 100.0 * (double)frontier_H / (double)limit;
                    double eta_h = (rate_T > 0) ? ((double)(limit - frontier_H) / (rate_T * 1e12) / 3600.0) : 0.0;
                    printf("[GPU%d | sid=%6llu/%zu | %6.3f%%] H=%18llu | %.3f T/s (%zu GPUs) | "
                           "G=%4u K=%4u gap=%4u | sc=%.1f sv=%.1f p2=%.1f ms | ETA=%.2fh\n",
                           r.gpu_id, (unsigned long long)frontier_sid, tasks.size(), pct,
                           (unsigned long long)frontier_H, rate_T, gpus.size(),
                           global_G, global_K, global_max_gap,
                           r.scatter_ms, r.sieve_ms, r.phase2_ms, eta_h);
                    fflush(stdout);
                }
            }
        });
    }

    for (auto &w : workers) w.join();
    if (fatal_error.load()) return 1;

    double total_s = std::chrono::duration<double>(std::chrono::steady_clock::now() - sweep_t0).count();
    printf("\n====================================================================\n");
    printf("SWEEP COMPLETE AND CERTIFIED TO X = %llu!\n", (unsigned long long)limit);
    printf("  Verified frontier H : %llu\n", (unsigned long long)frontier_H);
    printf("  Total primes pi(X)  : %llu\n", (unsigned long long)frontier_primes);
    printf("  Global G(pi(X))     : %u\n", global_G);
    printf("  Global K_window     : %u (<= W=%u; d_j(1)=1 verified for 1<=j<=%u)\n",
           global_K, P2_HALO_W, P2_HALO_W);
    printf("  Maximal prime gap   : %u\n", global_max_gap);
    printf("  Elapsed wall time   : %.2f s (%.3f hours)\n", total_s, total_s / 3600.0);
    printf("====================================================================\n");

    for (const auto &ms : MILESTONES) {
        if (ms.X == limit) {
            if (frontier_primes != ms.expected_pi) {
                fprintf(stderr, "FATAL ENDPOINT PI MISMATCH! got %llu expected %llu\n",
                        (unsigned long long)frontier_primes, (unsigned long long)ms.expected_pi);
                return 1;
            }
            printf("[CERTIFIED] Exact endpoint pi(%llu) = %llu matches OEIS A006880!\n",
                   (unsigned long long)limit, (unsigned long long)frontier_primes);
        }
    }
    return 0;
}

static std::vector<int> parse_gpus(const std::string &s) {
    std::vector<int> out;
    std::stringstream ss(s);
    std::string item;
    while (std::getline(ss, item, ',')) {
        if (!item.empty()) out.push_back(std::stoi(item));
    }
    return out;
}

int main(int argc, char **argv) {
    std::string mode = "test";
    std::vector<int> gpus = {0, 1};
    uint64_t limit = 100000000000000000ULL;
    uint64_t test_limit = 10000000000000ULL; // 10^13 Odlyzko record!
    std::string ckpt_dir = "checkpoint";
    SweepConfig cfg;
    uint32_t spot_every = 50u;

    for (int i = 1; i < argc; i++) {
        std::string a = argv[i];
        if (a == "--test") mode = "test";
        else if (a == "--bench") mode = "bench";
        else if (a == "--sweep") mode = "sweep";
        else if (a == "--gpus" && i + 1 < argc) gpus = parse_gpus(argv[++i]);
        else if (a == "--limit" && i + 1 < argc) limit = std::stoull(argv[++i]);
        else if (a == "--test-limit" && i + 1 < argc) test_limit = std::stoull(argv[++i]);
        else if (a == "--checkpoint" && i + 1 < argc) ckpt_dir = argv[++i];
        else if (a == "--nseg" && i + 1 < argc) cfg.n_seg = (uint32_t)std::stoul(argv[++i]);
        else if (a == "--pcut" && i + 1 < argc) cfg.p_cut = (uint32_t)std::stoul(argv[++i]);
        else if (a == "--ppriv" && i + 1 < argc) cfg.p_priv = (uint32_t)std::stoul(argv[++i]);
        else if (a == "--pmed" && i + 1 < argc) cfg.p_med = (uint32_t)std::stoul(argv[++i]);
        else if (a == "--dense-p2") cfg.use_dense_p2 = true;
        else if (a == "--spot-every" && i + 1 < argc) spot_every = (uint32_t)std::stoul(argv[++i]);
        else {
            fprintf(stderr, "Usage: %s [--test|--bench|--sweep] [--gpus 0,1] [--limit N] ...\n", argv[0]);
            return 1;
        }
    }

    if (ckpt_dir.rfind("~/", 0) == 0) {
        if (const char *home = getenv("HOME")) {
            ckpt_dir = std::string(home) + ckpt_dir.substr(1);
        }
    }

    if (mode == "test") return run_verification_tests(gpus[0], test_limit);
    if (mode == "bench") return run_benchmark(gpus);
    return run_sweep(gpus, limit, cfg, ckpt_dir, spot_every);
}
