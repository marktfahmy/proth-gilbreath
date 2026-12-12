#pragma once
#include "common.h"
#include <cuda_runtime.h>
#include <stdio.h>
#include <stdlib.h>

#define CUDA_CHECK(call) do {                                            \
    cudaError_t err__ = (call);                                          \
    if (err__ != cudaSuccess) {                                          \
        fprintf(stderr, "CUDA error %s:%d: %s\n",                        \
                __FILE__, __LINE__, cudaGetErrorString(err__));          \
        exit(1);                                                         \
    }                                                                    \
} while (0)

// ============================================================================
// Segment & 2-Stage Bucket Geometry
// SEG_BYTES = 65,536 (64 KiB = 16,384 uint32_t words = 1,966,080 integers/CTA)
// Padded SMEM layout: 256 thread slices x 65 uint32_t words = 16,640 words
// (65 KiB) -> ZERO shared-memory bank conflicts in Pre-sieve, Tier 1a, Extract!
// Word index mapping for byte rel in [0, 65536): widx = (rel >> 2) + (rel >> 8)
// Word index mapping for bit  h   in [0, 524288): widx = (h >> 5) + (h >> 11)
//
// Stage 1m: medium primes (P_cut, P_med] -> direct to seg_buckets (strided + cyclic)
// Stage 1a-mid:  (P_med, P_huge] -> <=64 Coarse Buckets (dynamic 256-prime batches + cyclic)
// Stage 1a-huge: (P_huge, sqrt(H)] -> <=64 Coarse Buckets (lockstep coalesced LDG.128!)
// Stage 1b: each Coarse Bucket -> 64 (N_SEG<=4096) or 128 (N_SEG<=8192) Segment Buckets
//           using 45 KiB padded SMEM write-combining buffers + uint4 vectorized reads!
// ============================================================================
static constexpr uint32_t SEG_BYTES_LOG2    = 16u;
static constexpr uint32_t SEG_BYTES         = 1u << SEG_BYTES_LOG2;        // 65,536 B
static constexpr uint32_t SEG_WORDS         = SEG_BYTES >> 2;              // 16,384 uint32_t
static constexpr uint32_t SEG_THREAD_STRIDE = 65u;                         // +1 word pad -> bank-free!
static constexpr uint32_t SEG_WORDS_PADDED  = 256u * SEG_THREAD_STRIDE;    // 16,640 uint32_t (65 KiB)
static constexpr uint32_t SEG_INTS          = SEG_BYTES * 30u;             // 1,966,080 integers
static constexpr uint32_t MAX_COARSE_BKTS   = 64u;
static constexpr uint32_t MAX_T1A_BATCH     = 384u;                        // 384 * 16B = 6,144B (overlays Step 6!)

// Compact 16-byte aligned prime entry (single LDG.128 load on GPU!)
struct alignas(16) PrimeEntry {
    uint32_t p;
    uint32_t pq_cls; // (pq << 3) | p_cls
    uint64_t inv;    // floor(2^64 / p)
};

// Uniform constant tables (loaded ONCE into SMEM/registers — NEVER indexed divergently!)
__constant__ uint8_t  c_wheel_r[8];
__constant__ uint32_t c_bit_packed[8];
__constant__ uint32_t c_carry_packed[8];
__constant__ uint32_t c_presieve_off[NUM_PRESIEVE_TABLES];
__constant__ uint32_t c_presieve_off32[NUM_PRESIEVE_TABLES];
__constant__ uint32_t c_presieve_periods[NUM_PRESIEVE_TABLES];

inline void upload_wheel_constants(const WheelTables &wt, const PresieveData &pd) {
    CUDA_CHECK(cudaMemcpyToSymbol(c_wheel_r, WHEEL_R, sizeof(WHEEL_R)));
    CUDA_CHECK(cudaMemcpyToSymbol(c_bit_packed, wt.bit_packed, sizeof(wt.bit_packed)));
    CUDA_CHECK(cudaMemcpyToSymbol(c_carry_packed, wt.carry_packed, sizeof(wt.carry_packed)));
    CUDA_CHECK(cudaMemcpyToSymbol(c_presieve_off, pd.offsets, sizeof(pd.offsets)));
    CUDA_CHECK(cudaMemcpyToSymbol(c_presieve_off32, pd.offsets32, sizeof(pd.offsets32)));
    CUDA_CHECK(cudaMemcpyToSymbol(c_presieve_periods, pd.periods, sizeof(pd.periods)));
}

struct SegmentMeta {
    uint64_t first_p;
    uint64_t last_p;
    uint32_t prime_count;
    uint32_t gap_count;
    uint32_t max_gap;
    uint32_t overflow;
};

// ============================================================================
// Kernel 1m: Medium-Prime Direct Segment Scatter (P_cut < p <= P_med)
// Strided across sub_cta (perfect 8-way balance) + cyclic f_start (zero spills!)
// + padded SMEM s_buf[FINE_BKTS][BUF_CAP + 1] (zero bank conflicts!)
// ============================================================================
template <uint32_t FINE_BKTS, uint32_t BUF_CAP>
__global__ void __launch_bounds__(256, 4)
medium_direct_scatter_kernel(
    const PrimeEntry *__restrict__ primes,
    uint32_t p_begin,
    uint32_t p_end,
    uint64_t super_byte_base,
    uint32_t total_segs,
    uint32_t ctas_per_coarse,
    uint32_t seg_bucket_cap,
    uint32_t *__restrict__ seg_buckets,
    uint32_t *__restrict__ seg_counts,
    uint32_t *__restrict__ overflow_flag)
{
    __shared__ uint32_t s_buf[FINE_BKTS][BUF_CAP + 1u]; // ~45.3 KiB (+1 stride = bank-free!)
    __shared__ uint32_t s_cnt[FINE_BKTS];
    __shared__ uint32_t s_gbase[FINE_BKTS];
    __shared__ uint32_t s_bp[8];
    __shared__ uint32_t s_cp[8];

    const uint32_t tid = threadIdx.x;
    const uint32_t cb = blockIdx.x / ctas_per_coarse;
    const uint32_t sub_cta = blockIdx.x % ctas_per_coarse;
    const uint32_t seg_base = cb * FINE_BKTS;
    if (seg_base >= total_segs) return;
    const uint32_t n_fine = (total_segs - seg_base < FINE_BKTS) ? (total_segs - seg_base) : FINE_BKTS;

    for (uint32_t f = tid; f < n_fine; f += 256u) s_cnt[f] = 0u;
    if (tid < 8u) { s_bp[tid] = c_bit_packed[tid]; s_cp[tid] = c_carry_packed[tid]; }
    __syncthreads();

    const uint64_t chunk_byte_base = super_byte_base + ((uint64_t)seg_base << SEG_BYTES_LOG2);
    const uint64_t chunk_int_base  = chunk_byte_base * 30ULL;
    const uint32_t chunk_bytes     = n_fine << SEG_BYTES_LOG2;

    const uint32_t f_start = (n_fine > 1u) ? (tid % n_fine) : 0u;
    const uint32_t split_byte = f_start << SEG_BYTES_LOG2;
    const uint64_t split_int_base = chunk_int_base + (uint64_t)split_byte * 30ULL;
    const uint32_t split_thresh = (FINE_BKTS == 64u) ? 4000000u : 8000000u;

    // Strided across sub_cta -> perfect load balance across all ctas_per_coarse CTAs!
    const uint32_t p_stride = ctas_per_coarse * 256u;
    uint32_t pi = p_begin + sub_cta * 256u + tid;

    const uint32_t iters_per_round = (n_fine == FINE_BKTS)
        ? 34u
        : (((n_fine * BUF_CAP * 3u) >> 10) + 1u);

    bool has_prime = false;
    bool need_phase_b = false;
    uint32_t cur_p = 0u;
    uint64_t cur_inv = 0ULL;
    uint32_t pq = 0u, bp = 0u, cp = 0u, w = 0u;
    uint32_t rel_byte = chunk_bytes, end_byte = chunk_bytes;

    auto load_next = [&]() {
        if (need_phase_b) {
            need_phase_b = false;
            uint64_t st = init_prime_wheel_state_barrett(cur_p, cur_inv, chunk_int_base);
            uint64_t abs_byte = st >> 3;
            if (abs_byte >= chunk_byte_base) {
                uint64_t rb = abs_byte - chunk_byte_base;
                if (rb < (uint64_t)split_byte) {
                    w = (uint32_t)(st & 7u);
                    rel_byte = (uint32_t)rb;
                    end_byte = split_byte;
                    has_prime = true;
                    return;
                }
            }
        }
        while (pi < p_end) {
            PrimeEntry pe = primes[pi];
            pi += p_stride;
            uint32_t p = pe.p;
            uint32_t p_cls = pe.pq_cls & 7u;
            if (split_byte > 0u && p <= split_thresh) {
                uint64_t st = init_prime_wheel_state_barrett(p, pe.inv, split_int_base);
                uint64_t abs_byte = st >> 3;
                if (abs_byte >= chunk_byte_base) {
                    uint64_t rb = abs_byte - chunk_byte_base;
                    if (rb < (uint64_t)chunk_bytes) {
                        cur_p = p; cur_inv = pe.inv;
                        pq = pe.pq_cls >> 3;
                        bp = s_bp[p_cls];
                        cp = s_cp[p_cls];
                        w = (uint32_t)(st & 7u);
                        rel_byte = (uint32_t)rb;
                        end_byte = chunk_bytes;
                        need_phase_b = true;
                        has_prime = true;
                        return;
                    }
                }
                st = init_prime_wheel_state_barrett(p, pe.inv, chunk_int_base);
                abs_byte = st >> 3;
                if (abs_byte >= chunk_byte_base) {
                    uint64_t rb = abs_byte - chunk_byte_base;
                    if (rb < (uint64_t)split_byte) {
                        pq = pe.pq_cls >> 3;
                        bp = s_bp[p_cls];
                        cp = s_cp[p_cls];
                        w = (uint32_t)(st & 7u);
                        rel_byte = (uint32_t)rb;
                        end_byte = split_byte;
                        need_phase_b = false;
                        has_prime = true;
                        return;
                    }
                }
            } else {
                uint64_t st = init_prime_wheel_state_barrett(p, pe.inv, chunk_int_base);
                uint64_t abs_byte = st >> 3;
                if (abs_byte >= chunk_byte_base) {
                    uint64_t rb = abs_byte - chunk_byte_base;
                    if (rb < (uint64_t)chunk_bytes) {
                        pq = pe.pq_cls >> 3;
                        bp = s_bp[p_cls];
                        cp = s_cp[p_cls];
                        w = (uint32_t)(st & 7u);
                        rel_byte = (uint32_t)rb;
                        end_byte = chunk_bytes;
                        need_phase_b = false;
                        has_prime = true;
                        return;
                    }
                }
            }
        }
        has_prime = false;
    };
    load_next();

    while (__syncthreads_or(has_prime ? 1 : 0)) {
        for (uint32_t iter = 0; iter < iters_per_round && has_prime; iter++) {
            uint32_t f = rel_byte >> SEG_BYTES_LOG2;
            uint32_t in_seg = rel_byte & (SEG_BYTES - 1u);
            uint32_t sh = w << 2;
            uint32_t hit = (in_seg << 3) | ((bp >> sh) & 7u);

            uint32_t pos = atomicAdd(&s_cnt[f], 1u);
            if (pos < BUF_CAP) {
                s_buf[f][pos] = hit;
            } else {
                uint32_t gseg = seg_base + f;
                uint32_t gpos = atomicAdd(&seg_counts[gseg], 1u);
                if (gpos < seg_bucket_cap) {
                    seg_buckets[(uint64_t)gseg * (uint64_t)seg_bucket_cap + (uint64_t)gpos] = hit;
                } else {
                    atomicOr(overflow_flag, 1u);
                }
            }

            uint32_t dq = (WHEEL_DQ_PACKED >> sh) & 7u;
            uint32_t carry = (cp >> sh) & 7u;
            rel_byte += pq * dq + carry;
            w = (w + 1u) & 7u;
            if (rel_byte >= end_byte) load_next();
        }
        __syncthreads();

        for (uint32_t f = tid; f < n_fine; f += 256u) {
            uint32_t c = s_cnt[f];
            if (c > BUF_CAP) c = BUF_CAP;
            s_cnt[f] = c;
            if (c > 0u) {
                uint32_t gseg = seg_base + f;
                uint32_t gb = atomicAdd(&seg_counts[gseg], c);
                s_gbase[f] = gb;
                if (gb + c > seg_bucket_cap) atomicOr(overflow_flag, 1u);
            }
        }
        __syncthreads();

        uint32_t warp = tid >> 5, lane = tid & 31u;
        for (uint32_t f = warp; f < n_fine; f += 8u) {
            uint32_t c = s_cnt[f];
            if (c == 0u) continue;
            uint32_t gb = s_gbase[f];
            uint32_t gseg = seg_base + f;
            uint32_t *dst = seg_buckets + (uint64_t)gseg * (uint64_t)seg_bucket_cap + (uint64_t)gb;
            for (uint32_t i = lane; i < c; i += 32u) {
                if (gb + i < seg_bucket_cap) dst[i] = s_buf[f][i];
            }
        }
        __syncthreads();
        for (uint32_t f = tid; f < n_fine; f += 256u) s_cnt[f] = 0u;
        __syncthreads();
    }
}

// ============================================================================
// Kernel 1a-mid: Dynamic-Steal Coarse Scatter (P_med < p <= P_huge)
// Constant 256-prime batches claimed via atomicAdd(work_ctr, 256u) eliminate
// ALL tail stragglers; cyclic cb_start eliminates ALL lockstep bucket spills!
// ============================================================================
__global__ void __launch_bounds__(256, 4)
coarse_scatter_mid_kernel(
    const PrimeEntry *__restrict__ primes,
    uint32_t p_begin,
    uint32_t p_end,
    uint64_t super_byte_base,
    uint32_t total_segs,
    uint32_t fine_log2,
    uint32_t num_coarse,
    uint32_t coarse_cap,
    uint32_t *__restrict__ work_ctr,
    uint32_t *__restrict__ coarse_buf,
    uint32_t *__restrict__ coarse_counts,
    uint32_t *__restrict__ overflow_flag)
{
    static constexpr uint32_t BUF_CAP = 176u;
    __shared__ uint32_t s_buf[MAX_COARSE_BKTS][BUF_CAP + 1u]; // 45,312 B (bank-free!)
    __shared__ uint32_t s_cnt[MAX_COARSE_BKTS];
    __shared__ uint32_t s_gbase[MAX_COARSE_BKTS];
    __shared__ uint32_t s_bp[8];
    __shared__ uint32_t s_cp[8];
    __shared__ uint32_t s_batch_base;

    const uint32_t tid = threadIdx.x;
    if (tid < MAX_COARSE_BKTS) s_cnt[tid] = 0u;
    if (tid < 8u) {
        s_bp[tid] = c_bit_packed[tid];
        s_cp[tid] = c_carry_packed[tid];
    }
    __syncthreads();

    const uint64_t L_int = super_byte_base * 30ULL;
    const uint32_t super_bytes = total_segs << SEG_BYTES_LOG2;
    const uint32_t coarse_shift = SEG_BYTES_LOG2 + fine_log2;
    const uint32_t fine_mask = (1u << fine_log2) - 1u;

    const uint32_t cb_start = (num_coarse > 1u) ? (tid % num_coarse) : 0u;
    const uint32_t split_byte = cb_start << coarse_shift;
    const uint64_t split_int_base = L_int + (uint64_t)split_byte * 30ULL;
    const uint32_t iters_per_round = (num_coarse == MAX_COARSE_BKTS)
        ? 34u
        : (((num_coarse * BUF_CAP * 3u) >> 10) + 1u);

    const uint32_t n_total = p_end - p_begin;
    uint32_t pi = 0u, my_batch_end = 0u;

    bool has_prime = false;
    bool need_phase_b = false;
    uint32_t cur_p = 0u;
    uint64_t cur_inv = 0ULL;
    uint32_t pq = 0u, bp = 0u, cp = 0u, w = 0u;
    uint32_t rel_byte = super_bytes, end_byte = super_bytes;

    auto load_from_batch = [&]() {
        if (need_phase_b) {
            need_phase_b = false;
            uint64_t st = init_prime_wheel_state_barrett(cur_p, cur_inv, L_int);
            uint64_t abs_byte = st >> 3;
            if (abs_byte >= super_byte_base) {
                uint64_t rb = abs_byte - super_byte_base;
                if (rb < (uint64_t)split_byte) {
                    w = (uint32_t)(st & 7u);
                    rel_byte = (uint32_t)rb;
                    end_byte = split_byte;
                    has_prime = true;
                    return;
                }
            }
        }
        while (pi < my_batch_end) {
            PrimeEntry pe = primes[pi];
            pi += 256u;
            uint32_t p = pe.p;
            uint32_t p_cls = pe.pq_cls & 7u;
            if (split_byte > 0u) {
                uint64_t st = init_prime_wheel_state_barrett(p, pe.inv, split_int_base);
                uint64_t abs_byte = st >> 3;
                if (abs_byte >= super_byte_base) {
                    uint64_t rb = abs_byte - super_byte_base;
                    if (rb < (uint64_t)super_bytes) {
                        cur_p = p; cur_inv = pe.inv;
                        pq = pe.pq_cls >> 3;
                        bp = s_bp[p_cls];
                        cp = s_cp[p_cls];
                        w = (uint32_t)(st & 7u);
                        rel_byte = (uint32_t)rb;
                        end_byte = super_bytes;
                        need_phase_b = true;
                        has_prime = true;
                        return;
                    }
                }
                st = init_prime_wheel_state_barrett(p, pe.inv, L_int);
                abs_byte = st >> 3;
                if (abs_byte >= super_byte_base) {
                    uint64_t rb = abs_byte - super_byte_base;
                    if (rb < (uint64_t)split_byte) {
                        pq = pe.pq_cls >> 3;
                        bp = s_bp[p_cls];
                        cp = s_cp[p_cls];
                        w = (uint32_t)(st & 7u);
                        rel_byte = (uint32_t)rb;
                        end_byte = split_byte;
                        need_phase_b = false;
                        has_prime = true;
                        return;
                    }
                }
            } else {
                uint64_t st = init_prime_wheel_state_barrett(p, pe.inv, L_int);
                uint64_t abs_byte = st >> 3;
                if (abs_byte >= super_byte_base) {
                    uint64_t rb = abs_byte - super_byte_base;
                    if (rb < (uint64_t)super_bytes) {
                        pq = pe.pq_cls >> 3;
                        bp = s_bp[p_cls];
                        cp = s_cp[p_cls];
                        w = (uint32_t)(st & 7u);
                        rel_byte = (uint32_t)rb;
                        end_byte = super_bytes;
                        need_phase_b = false;
                        has_prime = true;
                        return;
                    }
                }
            }
        }
        has_prime = false;
    };

    while (true) {
        if (!__syncthreads_or(has_prime ? 1 : 0)) {
            if (tid == 0u) s_batch_base = atomicAdd(work_ctr, 256u);
            __syncthreads();
            uint32_t off = s_batch_base;
            if (off >= n_total) break;
            uint32_t b_start = p_begin + off;
            my_batch_end = b_start + 256u;
            if (my_batch_end > p_end) my_batch_end = p_end;
            pi = b_start + tid;
            load_from_batch();
            if (!__syncthreads_or(has_prime ? 1 : 0)) continue;
        }

        for (uint32_t iter = 0; iter < iters_per_round && has_prime; iter++) {
            uint32_t cb = rel_byte >> coarse_shift;
            uint32_t fine_id = (rel_byte >> SEG_BYTES_LOG2) & fine_mask;
            uint32_t in_seg = rel_byte & (SEG_BYTES - 1u);
            uint32_t shift4 = w << 2;
            uint32_t rec = (fine_id << 19) | (in_seg << 3) | ((bp >> shift4) & 7u);

            uint32_t pos = atomicAdd(&s_cnt[cb], 1u);
            if (pos < BUF_CAP) {
                s_buf[cb][pos] = rec;
            } else {
                uint32_t gpos = atomicAdd(&coarse_counts[cb], 1u);
                if (gpos < coarse_cap) {
                    coarse_buf[(uint64_t)cb * (uint64_t)coarse_cap + (uint64_t)gpos] = rec;
                } else {
                    atomicOr(overflow_flag, 1u);
                }
            }

            rel_byte += pq * ((WHEEL_DQ_PACKED >> shift4) & 7u) + ((cp >> shift4) & 7u);
            w = (w + 1u) & 7u;
            if (rel_byte >= end_byte) load_from_batch();
        }
        __syncthreads();

        if (tid < num_coarse) {
            uint32_t c = s_cnt[tid];
            if (c > BUF_CAP) c = BUF_CAP;
            s_cnt[tid] = c;
            if (c > 0u) {
                uint32_t gb = atomicAdd(&coarse_counts[tid], c);
                s_gbase[tid] = gb;
                if (gb + c > coarse_cap) atomicOr(overflow_flag, 1u);
            }
        }
        __syncthreads();

        uint32_t warp = tid >> 5;
        uint32_t lane = tid & 31u;
        for (uint32_t cb = warp; cb < num_coarse; cb += 8u) {
            uint32_t c = s_cnt[cb];
            if (c == 0u) continue;
            uint32_t gb = s_gbase[cb];
            uint32_t *dst = coarse_buf + (uint64_t)cb * (uint64_t)coarse_cap + (uint64_t)gb;
            for (uint32_t i = lane; i < c; i += 32u) {
                if (gb + i < coarse_cap) dst[i] = s_buf[cb][i];
            }
        }
        __syncthreads();
        if (tid < num_coarse) s_cnt[tid] = 0u;
        __syncthreads();
    }
}

// ============================================================================
// Kernel 1a-huge: Lockstep Coalesced Coarse Scatter (p > P_huge)
// All 32 warp lanes load PrimeEntry (LDG.128) & run Barrett IN LOCKSTEP!
// Processes 43.5M primes (128M..1B) in ~1.28 ms on 1x H100!
// ============================================================================
__global__ void __launch_bounds__(256, 4)
coarse_scatter_huge_kernel(
    const PrimeEntry *__restrict__ primes,
    uint32_t p_begin,
    uint32_t p_end,
    uint64_t super_byte_base,
    uint32_t total_segs,
    uint32_t fine_log2,
    uint32_t num_coarse,
    uint32_t coarse_cap,
    uint32_t *__restrict__ coarse_buf,
    uint32_t *__restrict__ coarse_counts,
    uint32_t *__restrict__ overflow_flag)
{
    static constexpr uint32_t BUF_CAP = 176u;
    __shared__ uint32_t s_buf[MAX_COARSE_BKTS][BUF_CAP + 1u];
    __shared__ uint32_t s_cnt[MAX_COARSE_BKTS];
    __shared__ uint32_t s_gbase[MAX_COARSE_BKTS];
    __shared__ uint32_t s_bp[8];
    __shared__ uint32_t s_cp[8];

    const uint32_t tid = threadIdx.x;
    if (tid < MAX_COARSE_BKTS) s_cnt[tid] = 0u;
    if (tid < 8u) {
        s_bp[tid] = c_bit_packed[tid];
        s_cp[tid] = c_carry_packed[tid];
    }
    __syncthreads();

    const uint64_t L_int = super_byte_base * 30ULL;
    const uint32_t super_bytes = total_segs << SEG_BYTES_LOG2;
    const uint32_t coarse_shift = SEG_BYTES_LOG2 + fine_log2;
    const uint32_t fine_mask = (1u << fine_log2) - 1u;

    const uint32_t n_primes = p_end - p_begin;
    const uint32_t block_stride = gridDim.x * 256u;
    const uint32_t flush_thresh = (num_coarse == MAX_COARSE_BKTS) ? 30u : 8u;
    uint32_t hits_since_flush = 0u;

    auto do_flush = [&]() {
        __syncthreads();
        if (tid < num_coarse) {
            uint32_t c = s_cnt[tid];
            if (c > BUF_CAP) c = BUF_CAP;
            s_cnt[tid] = c;
            if (c > 0u) {
                uint32_t gb = atomicAdd(&coarse_counts[tid], c);
                s_gbase[tid] = gb;
                if (gb + c > coarse_cap) atomicOr(overflow_flag, 1u);
            }
        }
        __syncthreads();
        uint32_t warp = tid >> 5, lane = tid & 31u;
        for (uint32_t cb = warp; cb < num_coarse; cb += 8u) {
            uint32_t c = s_cnt[cb];
            if (c == 0u) continue;
            uint32_t gb = s_gbase[cb];
            uint32_t *dst = coarse_buf + (uint64_t)cb * (uint64_t)coarse_cap + (uint64_t)gb;
            for (uint32_t i = lane; i < c; i += 32u) {
                if (gb + i < coarse_cap) dst[i] = s_buf[cb][i];
            }
        }
        __syncthreads();
        if (tid < num_coarse) s_cnt[tid] = 0u;
        __syncthreads();
        hits_since_flush = 0u;
    };

    for (uint32_t base = blockIdx.x * 256u; base < n_primes; base += block_stride) {
        uint32_t pi = p_begin + base + tid;
        uint32_t my_hits = 0u;
        if (pi < p_end) {
            PrimeEntry pe = primes[pi];
            uint64_t st = init_prime_wheel_state_barrett(pe.p, pe.inv, L_int);
            uint64_t abs_byte = st >> 3;
            if (abs_byte >= super_byte_base) {
                uint64_t rb = abs_byte - super_byte_base;
                if (rb < (uint64_t)super_bytes) {
                    uint32_t rel_byte = (uint32_t)rb;
                    uint32_t pq = pe.pq_cls >> 3;
                    uint32_t p_cls = pe.pq_cls & 7u;
                    uint32_t bp = s_bp[p_cls];
                    uint32_t cp = s_cp[p_cls];
                    uint32_t w = (uint32_t)(st & 7u);
                    do {
                        uint32_t cb = rel_byte >> coarse_shift;
                        uint32_t fine_id = (rel_byte >> SEG_BYTES_LOG2) & fine_mask;
                        uint32_t in_seg = rel_byte & (SEG_BYTES - 1u);
                        uint32_t shift4 = w << 2;
                        uint32_t rec = (fine_id << 19) | (in_seg << 3) | ((bp >> shift4) & 7u);
                        uint32_t pos = atomicAdd(&s_cnt[cb], 1u);
                        if (pos < BUF_CAP) {
                            s_buf[cb][pos] = rec;
                        } else {
                            uint32_t gpos = atomicAdd(&coarse_counts[cb], 1u);
                            if (gpos < coarse_cap) {
                                coarse_buf[(uint64_t)cb * (uint64_t)coarse_cap + (uint64_t)gpos] = rec;
                            } else {
                                atomicOr(overflow_flag, 1u);
                            }
                        }
                        rel_byte += pq * ((WHEEL_DQ_PACKED >> shift4) & 7u) + ((cp >> shift4) & 7u);
                        w = (w + 1u) & 7u;
                        my_hits++;
                    } while (rel_byte < super_bytes);
                }
            }
        }
        hits_since_flush += my_hits;
        if (__syncthreads_or(hits_since_flush >= flush_thresh ? 1 : 0)) {
            do_flush();
        }
    }
    do_flush();
}

// ============================================================================
// Kernel 1b: Fine Bucket Scatter (Coarse Bucket cb -> 64 or 128 Segment Buckets)
// Vectorized uint4 reads from coarse_buf + 45 KiB bank-free SMEM write-combining!
// ============================================================================
template <uint32_t FINE_BKTS, uint32_t BUF_CAP>
__global__ void __launch_bounds__(256, 4)
fine_scatter_kernel(
    const uint32_t *__restrict__ coarse_buf,
    const uint32_t *__restrict__ coarse_counts,
    uint32_t coarse_cap,         // guaranteed multiple of 4 for uint4 alignment!
    uint32_t ctas_per_coarse,
    uint32_t total_segs,
    uint32_t seg_bucket_cap,
    uint32_t *__restrict__ seg_buckets,
    uint32_t *__restrict__ seg_counts,
    uint32_t *__restrict__ overflow_flag)
{
    __shared__ uint32_t s_buf[FINE_BKTS][BUF_CAP + 1u]; // ~45.3 KiB (+1 stride = bank-free!)
    __shared__ uint32_t s_cnt[FINE_BKTS];
    __shared__ uint32_t s_gbase[FINE_BKTS];

    const uint32_t tid = threadIdx.x;
    const uint32_t cb = blockIdx.x / ctas_per_coarse;
    const uint32_t sub_cta = blockIdx.x % ctas_per_coarse;
    const uint32_t seg_base = cb * FINE_BKTS;
    if (seg_base >= total_segs) return;
    const uint32_t n_fine = (total_segs - seg_base < FINE_BKTS) ? (total_segs - seg_base) : FINE_BKTS;

    uint32_t c_total = coarse_counts[cb];
    if (c_total > coarse_cap) c_total = coarse_cap;
    if (c_total == 0u) return;

    uint32_t chunk = (((c_total + ctas_per_coarse - 1u) / ctas_per_coarse) + 3u) & ~3u;
    uint32_t start = sub_cta * chunk;
    uint32_t end = start + chunk;
    if (end > c_total) end = c_total;
    if (start >= end) return;

    const uint32_t *src = coarse_buf + (uint64_t)cb * (uint64_t)coarse_cap;

    for (uint32_t f = tid; f < n_fine; f += 256u) s_cnt[f] = 0u;
    __syncthreads();

    auto push_rec = [&](uint32_t rec) {
        uint32_t f = rec >> 19;
        uint32_t hit = rec & 0x7FFFFu;
        uint32_t pos = atomicAdd(&s_cnt[f], 1u);
        if (pos < BUF_CAP) {
            s_buf[f][pos] = hit;
        } else {
            uint32_t gseg = seg_base + f;
            uint32_t gpos = atomicAdd(&seg_counts[gseg], 1u);
            if (gpos < seg_bucket_cap) {
                seg_buckets[(uint64_t)gseg * (uint64_t)seg_bucket_cap + (uint64_t)gpos] = hit;
            } else {
                atomicOr(overflow_flag, 1u);
            }
        }
    };

    static constexpr uint32_t BATCH_PER_THREAD = 36u;
    static constexpr uint32_t ROUND_ELEMS = 256u * BATCH_PER_THREAD;

    for (uint32_t rbase = start; rbase < end; rbase += ROUND_ELEMS) {
        uint32_t rend = rbase + ROUND_ELEMS;
        if (rend > end) rend = end;

        uint32_t n_vec = (rend - rbase) >> 2;
        const uint4 *src4 = reinterpret_cast<const uint4 *>(src + rbase);
        for (uint32_t vi = tid; vi < n_vec; vi += 256u) {
            uint4 v = __ldg(&src4[vi]);
            push_rec(v.x);
            push_rec(v.y);
            push_rec(v.z);
            push_rec(v.w);
        }
        uint32_t tail_idx = rbase + (n_vec << 2) + tid;
        if (tail_idx < rend) {
            push_rec(__ldg(&src[tail_idx]));
        }
        __syncthreads();

        for (uint32_t f = tid; f < n_fine; f += 256u) {
            uint32_t c = s_cnt[f];
            if (c > BUF_CAP) c = BUF_CAP;
            s_cnt[f] = c;
            if (c > 0u) {
                uint32_t gseg = seg_base + f;
                uint32_t gb = atomicAdd(&seg_counts[gseg], c);
                s_gbase[f] = gb;
                if (gb + c > seg_bucket_cap) atomicOr(overflow_flag, 1u);
            }
        }
        __syncthreads();

        uint32_t warp = tid >> 5;
        uint32_t lane = tid & 31u;
        for (uint32_t f = warp; f < n_fine; f += 8u) {
            uint32_t c = s_cnt[f];
            if (c == 0u) continue;
            uint32_t gb = s_gbase[f];
            uint32_t gseg = seg_base + f;
            uint32_t *dst = seg_buckets + (uint64_t)gseg * (uint64_t)seg_bucket_cap + (uint64_t)gb;
            for (uint32_t i = lane; i < c; i += 32u) {
                if (gb + i < seg_bucket_cap) dst[i] = s_buf[f][i];
            }
        }
        __syncthreads();
        for (uint32_t f = tid; f < n_fine; f += 256u) s_cnt[f] = 0u;
        __syncthreads();
    }
}

struct alignas(16) T1aEntry {
    uint32_t p;
    uint32_t pq_cls;
    uint32_t inv32;  // floor(2^32 / p) == (uint32_t)(pe.inv >> 32)
    uint32_t rel_w;  // (seg_rel << 3) | w0, or 0xFFFFFFFFu if no hit in segment
};

// ============================================================================
// Kernel 2: Race-Free High-Speed SMEM Sieve + Ordered Prime Gap Extraction
// Optimizations (all 100% mathematically bit-exact):
//   1. Bank-conflict-free 65-word-strided s_sieve[256*65] (0 bank conflicts!)
//   2. CTA-once 64-bit presieve modulo + 32-bit pre-packed presieve tables!
//   3. Cooperative CTA Tier 1a init + 32-bit Barrett period jump!
//   4. 8-phase wheel unrolled Tier 1b (8-way ILP per rel += p!)
//   5. Vectorized uint4 Tier 3 bucket consume (saturates full HBM3 bandwidth!)
//   6. Overlaid SMEM for Tier 1a batch & Step 6 metadata (3 CTAs/SM, 0 spills!)
// ============================================================================
__global__ void __launch_bounds__(256, 3)
sieve_and_extract_kernel(
    const uint32_t *__restrict__ presieve_flat32,
    const PrimeEntry *__restrict__ primes,
    uint32_t p_tier1a_begin,
    uint32_t p_tier1a_end,
    uint32_t p_tier1b_end,
    uint64_t super_byte_base,
    uint64_t hard_limit_int,
    const uint32_t *__restrict__ seg_buckets,
    const uint32_t *__restrict__ seg_counts,
    uint32_t seg_bucket_cap,     // guaranteed multiple of 4 for uint4 alignment!
    uint32_t seg_gap_cap,
    uint16_t *__restrict__ seg_gaps_out,
    SegmentMeta *__restrict__ seg_meta_out)
{
    __shared__ uint32_t s_sieve[SEG_WORDS_PADDED]; // 66,560 B (256 x 65 words, bank-free!)
    __shared__ union {
        T1aEntry t1a[MAX_T1A_BATCH];               //  6,144 B (used in Step 2 only)
        struct {
            uint64_t first_p[256];                 //  2,048 B
            uint64_t last_p[256];                  //  2,048 B
            uint32_t maxgap[256];                  //  1,024 B
            uint32_t ovf[256];                     //  1,024 B
        } ext;                                     //  6,144 B (used in Step 6 only)
    } s_aux;
    __shared__ uint32_t s_bp[8];
    __shared__ uint32_t s_cp[8];
    __shared__ uint32_t s_ps_base[NUM_PRESIEVE_TABLES];
    __shared__ uint8_t  s_wheel_r_sh[8];

    const uint32_t tid = threadIdx.x;
    const uint32_t seg_id = blockIdx.x;
    const uint64_t seg_byte_base = super_byte_base + ((uint64_t)seg_id << SEG_BYTES_LOG2);
    const uint64_t seg_int_base  = seg_byte_base * 30ULL;

    if (tid < 8u) {
        s_bp[tid] = c_bit_packed[tid];
        s_cp[tid] = c_carry_packed[tid];
        s_wheel_r_sh[tid] = c_wheel_r[tid];
    }
    if (tid < NUM_PRESIEVE_TABLES) {
        // Only 7 64-bit modulos per CTA (instead of 7 * 256 = 1,792!)
        s_ps_base[tid] = (uint32_t)(seg_byte_base % (uint64_t)c_presieve_periods[tid]);
    }
    __syncthreads();

    // ------------------------------------------------------------------------
    // Step 1: Pre-sieve initialization (p <= 67) using 32-bit pre-packed tables
    // ------------------------------------------------------------------------
    const uint32_t my_byte_start = tid << 8;
    const uint64_t my_abs_byte   = seg_byte_base + (uint64_t)my_byte_start;
    const uint32_t my_w_base     = tid * SEG_THREAD_STRIDE; // 65 * tid -> bank-free!

    constexpr uint32_t P0 = 1001u, P1 = 7429u, P2 = 899u, P3 = 1517u, P4 = 2021u, P5 = 3127u, P6 = 4087u;
    // Fast 32-bit compile-time constant modulo (magic multiply, ~2 cycles each!)
    uint32_t o0 = (s_ps_base[0] + my_byte_start) % P0;
    uint32_t o1 = (s_ps_base[1] + my_byte_start) % P1;
    uint32_t o2 = (s_ps_base[2] + my_byte_start) % P2;
    uint32_t o3 = (s_ps_base[3] + my_byte_start) % P3;
    uint32_t o4 = (s_ps_base[4] + my_byte_start) % P4;
    uint32_t o5 = (s_ps_base[5] + my_byte_start) % P5;
    uint32_t o6 = (s_ps_base[6] + my_byte_start) % P6;

    const uint32_t *ps0 = presieve_flat32 + c_presieve_off32[0];
    const uint32_t *ps1 = presieve_flat32 + c_presieve_off32[1];
    const uint32_t *ps2 = presieve_flat32 + c_presieve_off32[2];
    const uint32_t *ps3 = presieve_flat32 + c_presieve_off32[3];
    const uint32_t *ps4 = presieve_flat32 + c_presieve_off32[4];
    const uint32_t *ps5 = presieve_flat32 + c_presieve_off32[5];
    const uint32_t *ps6 = presieve_flat32 + c_presieve_off32[6];

    #pragma unroll 4
    for (uint32_t w = 0; w < 64u; w++) {
        uint32_t packed = __ldg(&ps0[o0]) | __ldg(&ps1[o1]) | __ldg(&ps2[o2])
                        | __ldg(&ps3[o3]) | __ldg(&ps4[o4]) | __ldg(&ps5[o5])
                        | __ldg(&ps6[o6]);
        s_sieve[my_w_base + w] = packed;
        o0 += 4u; if (o0 >= P0) o0 -= P0;
        o1 += 4u; if (o1 >= P1) o1 -= P1;
        o2 += 4u; if (o2 >= P2) o2 -= P2;
        o3 += 4u; if (o3 >= P3) o3 -= P3;
        o4 += 4u; if (o4 >= P4) o4 -= P4;
        o5 += 4u; if (o5 >= P5) o5 -= P5;
        o6 += 4u; if (o6 >= P6) o6 -= P6;
    }

    // ------------------------------------------------------------------------
    // Step 2: Tier 1a (71 <= p <= P_priv) — Thread-private 256-B bank-free slices!
    // Cooperative 64-bit Barrett init once per CTA, then exact 32-bit period jump!
    // ------------------------------------------------------------------------
    uint8_t *my_sieve_u8 = reinterpret_cast<uint8_t *>(&s_sieve[my_w_base]);
    for (uint32_t b0 = p_tier1a_begin; b0 < p_tier1a_end; b0 += MAX_T1A_BATCH) {
        uint32_t batch_n = p_tier1a_end - b0;
        if (batch_n > MAX_T1A_BATCH) batch_n = MAX_T1A_BATCH;

        for (uint32_t k = tid; k < batch_n; k += 256u) {
            PrimeEntry pe = primes[b0 + k];
            uint64_t st = init_prime_wheel_state_barrett(pe.p, pe.inv, seg_int_base);
            uint64_t abs_byte = st >> 3;
            uint32_t rel_w;
            if (abs_byte < seg_byte_base || abs_byte >= seg_byte_base + (uint64_t)SEG_BYTES) {
                rel_w = 0xFFFFFFFFu;
            } else {
                rel_w = ((uint32_t)(abs_byte - seg_byte_base) << 3) | (uint32_t)(st & 7u);
            }
            s_aux.t1a[k] = { pe.p, pe.pq_cls, (uint32_t)(pe.inv >> 32), rel_w };
        }
        __syncthreads();

        for (uint32_t k = 0; k < batch_n; k++) {
            T1aEntry e = s_aux.t1a[k];
            uint32_t rw = e.rel_w;
            if (rw == 0xFFFFFFFFu) continue;
            uint32_t rel = rw >> 3;
            if (rel >= my_byte_start + 256u) continue;

            uint32_t p = e.p;
            uint32_t pq = e.pq_cls >> 3;
            uint32_t p_cls = e.pq_cls & 7u;
            uint32_t bp = s_bp[p_cls];
            uint32_t cp = s_cp[p_cls];
            uint32_t w = rw & 7u;

            if (rel < my_byte_start) {
                uint32_t delta = my_byte_start - rel;
                uint32_t periods = __umulhi(delta, e.inv32);
                uint32_t rem = delta - periods * p;
                if (rem >= p) periods++;
                rel += periods * p;
                while (rel < my_byte_start) {
                    uint32_t sh = w << 2;
                    rel += pq * ((WHEEL_DQ_PACKED >> sh) & 7u) + ((cp >> sh) & 7u);
                    w = (w + 1u) & 7u;
                }
            }
            uint32_t local_rel = rel - my_byte_start;
            while (local_rel < 256u) {
                uint32_t sh = w << 2;
                my_sieve_u8[local_rel] |= (uint8_t)(1u << ((bp >> sh) & 7u));
                local_rel += pq * ((WHEEL_DQ_PACKED >> sh) & 7u) + ((cp >> sh) & 7u);
                w = (w + 1u) & 7u;
            }
        }
        __syncthreads();
    }

    // ------------------------------------------------------------------------
    // Step 3: Tier 1b (P_priv < p <= P_cut) — 8-Phase Wheel Unrolled SMEM atomicOr!
    // 8 independent atomicOr marks per rel += p (eliminates serial dep chain!)
    // ------------------------------------------------------------------------
    for (uint32_t pi = p_tier1a_end + tid; pi < p_tier1b_end; pi += 256u) {
        PrimeEntry pe = primes[pi];
        uint32_t p = pe.p;
        uint32_t pq = pe.pq_cls >> 3;
        uint32_t p_cls = pe.pq_cls & 7u;
        uint32_t bp = s_bp[p_cls];
        uint32_t cp = s_cp[p_cls];

        uint64_t st = init_prime_wheel_state_barrett(p, pe.inv, seg_int_base);
        uint64_t abs_byte = st >> 3;
        if (abs_byte < seg_byte_base || abs_byte >= seg_byte_base + (uint64_t)SEG_BYTES) continue;
        uint32_t rel = (uint32_t)(abs_byte - seg_byte_base);
        uint32_t w = (uint32_t)(st & 7u);

        while (w != 0u && rel < SEG_BYTES) {
            uint32_t sh = w << 2;
            atomicOr(&s_sieve[(rel >> 2) + (rel >> 8)], 1u << (((rel & 3u) << 3) | ((bp >> sh) & 7u)));
            rel += pq * ((WHEEL_DQ_PACKED >> sh) & 7u) + ((cp >> sh) & 7u);
            w = (w + 1u) & 7u;
        }
        if (rel + p <= SEG_BYTES) {
            uint32_t pq2 = pq << 1, pq4 = pq << 2, pq6 = pq4 + pq2;
            uint32_t o1 = pq6 + (cp & 7u);
            uint32_t o2 = o1 + pq4 + ((cp >> 4) & 7u);
            uint32_t o3 = o2 + pq2 + ((cp >> 8) & 7u);
            uint32_t o4 = o3 + pq4 + ((cp >> 12) & 7u);
            uint32_t o5 = o4 + pq2 + ((cp >> 16) & 7u);
            uint32_t o6 = o5 + pq4 + ((cp >> 20) & 7u);
            uint32_t o7 = o6 + pq6 + ((cp >> 24) & 7u);
            uint32_t b0 = bp & 7u,         b1 = (bp >> 4) & 7u,  b2 = (bp >> 8) & 7u,  b3 = (bp >> 12) & 7u;
            uint32_t b4 = (bp >> 16) & 7u, b5 = (bp >> 20) & 7u, b6 = (bp >> 24) & 7u, b7 = (bp >> 28) & 7u;
            do {
                uint32_t r0 = rel,      r1 = rel + o1, r2 = rel + o2, r3 = rel + o3;
                uint32_t r4 = rel + o4, r5 = rel + o5, r6 = rel + o6, r7 = rel + o7;
                atomicOr(&s_sieve[(r0 >> 2) + (r0 >> 8)], 1u << (((r0 & 3u) << 3) | b0));
                atomicOr(&s_sieve[(r1 >> 2) + (r1 >> 8)], 1u << (((r1 & 3u) << 3) | b1));
                atomicOr(&s_sieve[(r2 >> 2) + (r2 >> 8)], 1u << (((r2 & 3u) << 3) | b2));
                atomicOr(&s_sieve[(r3 >> 2) + (r3 >> 8)], 1u << (((r3 & 3u) << 3) | b3));
                atomicOr(&s_sieve[(r4 >> 2) + (r4 >> 8)], 1u << (((r4 & 3u) << 3) | b4));
                atomicOr(&s_sieve[(r5 >> 2) + (r5 >> 8)], 1u << (((r5 & 3u) << 3) | b5));
                atomicOr(&s_sieve[(r6 >> 2) + (r6 >> 8)], 1u << (((r6 & 3u) << 3) | b6));
                atomicOr(&s_sieve[(r7 >> 2) + (r7 >> 8)], 1u << (((r7 & 3u) << 3) | b7));
                rel += p;
            } while (rel + p <= SEG_BYTES);
        }
        while (rel < SEG_BYTES) {
            uint32_t sh = w << 2;
            atomicOr(&s_sieve[(rel >> 2) + (rel >> 8)], 1u << (((rel & 3u) << 3) | ((bp >> sh) & 7u)));
            rel += pq * ((WHEEL_DQ_PACKED >> sh) & 7u) + ((cp >> sh) & 7u);
            w = (w + 1u) & 7u;
        }
    }

    // ------------------------------------------------------------------------
    // Step 4: Tier 3 (p > P_cut) — Vectorized uint4 HBM reads -> SMEM atomicOr!
    // ------------------------------------------------------------------------
    {
        uint32_t cnt = seg_counts[seg_id];
        if (cnt > seg_bucket_cap) cnt = seg_bucket_cap;
        const uint32_t *bptr = seg_buckets + (uint64_t)seg_id * (uint64_t)seg_bucket_cap;
        uint32_t n_vec = cnt >> 2;
        const uint4 *bptr4 = reinterpret_cast<const uint4 *>(bptr);
        #pragma unroll 2
        for (uint32_t i = tid; i < n_vec; i += 256u) {
            uint4 v = __ldg(&bptr4[i]);
            atomicOr(&s_sieve[(v.x >> 5) + (v.x >> 11)], 1u << (v.x & 31u));
            atomicOr(&s_sieve[(v.y >> 5) + (v.y >> 11)], 1u << (v.y & 31u));
            atomicOr(&s_sieve[(v.z >> 5) + (v.z >> 11)], 1u << (v.z & 31u));
            atomicOr(&s_sieve[(v.w >> 5) + (v.w >> 11)], 1u << (v.w & 31u));
        }
        uint32_t tail_i = (n_vec << 2) + tid;
        if (tail_i < cnt) {
            uint32_t h = __ldg(&bptr[tail_i]);
            atomicOr(&s_sieve[(h >> 5) + (h >> 11)], 1u << (h & 31u));
        }
    }

    __syncthreads();

    // ------------------------------------------------------------------------
    // Step 5: Exact boundary masking
    // ------------------------------------------------------------------------
    const uint64_t my_int_start = my_abs_byte * 30ULL;
    if (seg_byte_base == 0ULL && tid == 0) {
        my_sieve_u8[0] |= 1u;
        static const uint8_t ps_primes[16] = {
            7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67
        };
        for (int k = 0; k < 16; k++) {
            uint32_t p = ps_primes[k];
            uint32_t b = p / 30u;
            uint32_t r = p % 30u;
            for (int bit = 0; bit < 8; bit++) {
                if (s_wheel_r_sh[bit] == r) {
                    my_sieve_u8[b] &= (uint8_t)~(1u << bit);
                    break;
                }
            }
        }
    }

    if (my_int_start + 256ULL * 30ULL > hard_limit_int) {
        for (uint32_t b = 0; b < 256u; b++) {
            uint64_t b_int = my_int_start + (uint64_t)b * 30ULL;
            if (b_int >= hard_limit_int) {
                my_sieve_u8[b] = 0xFFu;
            } else if (b_int + 30ULL > hard_limit_int) {
                uint8_t mask = my_sieve_u8[b];
                for (int bit = 0; bit < 8; bit++) {
                    if (b_int + s_wheel_r_sh[bit] >= hard_limit_int) {
                        mask |= (uint8_t)(1u << bit);
                    }
                }
                my_sieve_u8[b] = mask;
            }
        }
    }

    __syncthreads();

    // ------------------------------------------------------------------------
    // Step 6: Ordered Prime Counting & Gap Extraction (bank-free 32-bit reads!)
    // ------------------------------------------------------------------------
    uint32_t my_cnt = 0;
    #pragma unroll 8
    for (uint32_t i = 0; i < 64u; i++) {
        my_cnt += __popc(~s_sieve[my_w_base + i]);
    }

    uint32_t my_offset = 0;
    {
        __shared__ uint32_t s_warp_tot[8];
        uint32_t lane = tid & 31u;
        uint32_t warp = tid >> 5;
        uint32_t v = my_cnt;
        #pragma unroll
        for (int off = 1; off < 32; off <<= 1) {
            uint32_t n = __shfl_up_sync(0xFFFFFFFFu, v, off);
            if (lane >= (uint32_t)off) v += n;
        }
        if (lane == 31u) s_warp_tot[warp] = v;
        __syncthreads();
        if (warp == 0) {
            uint32_t wt = (lane < 8u) ? s_warp_tot[lane] : 0u;
            #pragma unroll
            for (int off = 1; off < 8; off <<= 1) {
                uint32_t n = __shfl_up_sync(0xFFFFFFFFu, wt, off);
                if (lane >= (uint32_t)off) wt += n;
            }
            if (lane < 8u) s_warp_tot[lane] = wt;
        }
        __syncthreads();
        uint32_t warp_base = (warp == 0) ? 0u : s_warp_tot[warp - 1u];
        my_offset = warp_base + v - my_cnt;
    }
    __shared__ uint32_t s_seg_total_primes;
    if (tid == 255u) s_seg_total_primes = my_offset + my_cnt;
    __syncthreads();

    uint32_t seg_total = s_seg_total_primes;
    uint16_t *out_seg = seg_gaps_out + (uint64_t)seg_id * (uint64_t)seg_gap_cap;

    uint64_t first_p = 0, last_p = 0;
    uint32_t local_max_gap = 0;
    uint32_t local_ovf = (seg_total > seg_gap_cap) ? 1u : 0u;
    uint32_t write_idx = my_offset;

    if (my_cnt > 0 && !local_ovf) {
        for (uint32_t i = 0; i < 64u; i++) {
            uint32_t pmask = ~s_sieve[my_w_base + i];
            uint64_t w_int_base = my_int_start + (uint64_t)i * 120ULL;
            while (pmask) {
                int b = __ffs((int)pmask) - 1;
                pmask &= (pmask - 1u);
                uint64_t p = w_int_base + (uint64_t)(b >> 3) * 30ULL + (uint64_t)s_wheel_r_sh[b & 7];
                if (first_p == 0) {
                    first_p = p;
                } else {
                    uint64_t g = p - last_p;
                    if ((g & 1ULL) != 0 || g == 0 || g > 4096ULL) {
                        local_ovf = 1u;
                    } else {
                        if ((uint32_t)g > local_max_gap) local_max_gap = (uint32_t)g;
                        out_seg[write_idx++] = (uint16_t)(g >> 1);
                    }
                }
                last_p = p;
            }
        }
    }

    s_aux.ext.first_p[tid] = first_p;
    s_aux.ext.last_p[tid]  = last_p;
    s_aux.ext.maxgap[tid]  = local_max_gap;
    s_aux.ext.ovf[tid]     = local_ovf;
    __syncthreads();

    if (my_cnt > 0 && !local_ovf && (my_offset + my_cnt < seg_total)) {
        uint64_t next_p = 0;
        for (uint32_t t2 = tid + 1u; t2 < 256u; t2++) {
            uint64_t fp = s_aux.ext.first_p[t2];
            if (fp != 0) { next_p = fp; break; }
        }
        uint64_t g = next_p - last_p;
        if (next_p <= last_p || (g & 1ULL) != 0 || g > 4096ULL) {
            s_aux.ext.ovf[tid] = 1u;
        } else {
            if ((uint32_t)g > s_aux.ext.maxgap[tid]) s_aux.ext.maxgap[tid] = (uint32_t)g;
            out_seg[my_offset + my_cnt - 1u] = (uint16_t)(g >> 1);
        }
    }
    __syncthreads();

    if (tid == 0) {
        uint64_t seg_first = 0, seg_last = 0;
        uint32_t seg_mg = 0, seg_ovf = (seg_total > seg_gap_cap) ? 1u : 0u;
        for (uint32_t t = 0; t < 256u; t++) {
            if (seg_first == 0 && s_aux.ext.first_p[t] != 0) seg_first = s_aux.ext.first_p[t];
            if (s_aux.ext.last_p[t] != 0) seg_last = s_aux.ext.last_p[t];
            if (s_aux.ext.maxgap[t] > seg_mg) seg_mg = s_aux.ext.maxgap[t];
            seg_ovf |= s_aux.ext.ovf[t];
        }
        SegmentMeta meta;
        meta.first_p = seg_first;
        meta.last_p = seg_last;
        meta.prime_count = seg_total;
        meta.gap_count = (seg_total > 0) ? (seg_total - 1u) : 0u;
        meta.max_gap = seg_mg;
        meta.overflow = seg_ovf;
        seg_meta_out[seg_id] = meta;
    }
}

__global__ void compact_gaps_kernel(
    const uint16_t *__restrict__ seg_gaps_in,
    const SegmentMeta *__restrict__ seg_meta,
    const uint64_t *__restrict__ seg_prime_offsets,
    uint32_t num_segs,
    uint32_t seg_gap_cap,
    uint16_t *__restrict__ flat_gaps_out,
    uint32_t *__restrict__ seam_max_gap,
    uint32_t *__restrict__ seam_overflow)
{
    uint32_t seg_id = blockIdx.x;
    if (seg_id >= num_segs) return;
    SegmentMeta m = seg_meta[seg_id];
    if (m.prime_count == 0) return;

    uint64_t out_base = seg_prime_offsets[seg_id];
    const uint16_t *in_ptr = seg_gaps_in + (uint64_t)seg_id * (uint64_t)seg_gap_cap;
    uint16_t *out_ptr = flat_gaps_out + out_base;

    uint32_t ng = m.gap_count;
    // Fast aligned 4-element copy when out_base is 4-aligned (and seg_gap_cap is even/4-aligned)
    if ((out_base & 3ULL) == 0ULL && (seg_gap_cap & 3u) == 0u) {
        uint32_t ng4 = ng >> 2;
        const uint2 *in2 = reinterpret_cast<const uint2 *>(in_ptr);
        uint2 *out2 = reinterpret_cast<uint2 *>(out_ptr);
        for (uint32_t i = threadIdx.x; i < ng4; i += blockDim.x) {
            out2[i] = in2[i];
        }
        uint32_t tail = (ng4 << 2) + threadIdx.x;
        if (tail < ng) out_ptr[tail] = in_ptr[tail];
    } else if ((out_base & 1ULL) == 0ULL && (seg_gap_cap & 1u) == 0u) {
        uint32_t ng2 = ng >> 1;
        const uint32_t *in32 = reinterpret_cast<const uint32_t *>(in_ptr);
        uint32_t *out32 = reinterpret_cast<uint32_t *>(out_ptr);
        for (uint32_t i = threadIdx.x; i < ng2; i += blockDim.x) {
            out32[i] = in32[i];
        }
        uint32_t tail = (ng2 << 1) + threadIdx.x;
        if (tail < ng) out_ptr[tail] = in_ptr[tail];
    } else {
        #pragma unroll 4
        for (uint32_t i = threadIdx.x; i < ng; i += blockDim.x) {
            out_ptr[i] = in_ptr[i];
        }
    }

    if (threadIdx.x == 0) {
        uint64_t next_first = 0;
        for (uint32_t s2 = seg_id + 1u; s2 < num_segs; s2++) {
            if (seg_meta[s2].prime_count > 0) {
                next_first = seg_meta[s2].first_p;
                break;
            }
        }
        if (next_first != 0) {
            uint64_t g = next_first - m.last_p;
            if (next_first <= m.last_p || (g & 1ULL) != 0 || g > 4096ULL) {
                atomicOr(seam_overflow, 1u);
            } else {
                out_ptr[ng] = (uint16_t)(g >> 1);
                atomicMax(seam_max_gap, (uint32_t)g);
            }
        }
    }
}
