#include "common.h"
#include "gpu_sieve.cuh"
#include "gpu_phase2.cuh"
#include <chrono>

// Quick internal clock64() breakdown of sieve_and_extract_kernel on 10^17!
__global__ void __launch_bounds__(256, 3)
sieve_profile_kernel(
    const uint8_t *__restrict__ presieve_flat,
    const PrimeEntry *__restrict__ primes,
    uint32_t p_tier1a_begin, uint32_t p_tier1a_end, uint32_t p_tier1b_end,
    uint64_t super_byte_base, uint64_t hard_limit_int,
    const uint16_t *__restrict__ sub_buckets, const uint32_t *__restrict__ sub_counts,
    uint32_t sub_bucket_cap, uint32_t seg_gap_cap,
    uint16_t *__restrict__ seg_gaps_out, SegmentMeta *__restrict__ seg_meta_out,
    uint64_t *__restrict__ cycles_out)
{
    __shared__ uint32_t s_sieve[SEG_WORDS];
    __shared__ uint64_t s_thread_first_p[256];
    __shared__ uint64_t s_thread_last_p[256];
    __shared__ uint32_t s_thread_maxgap[256];
    __shared__ uint32_t s_thread_ovf[256];

    const uint32_t tid = threadIdx.x;
    const uint32_t seg_id = blockIdx.x;
    const uint64_t seg_byte_base = super_byte_base + ((uint64_t)seg_id << SEG_BYTES_LOG2);
    const uint64_t seg_int_base = seg_byte_base * 30ULL;

    uint64_t c0 = clock64();

    // Step 1: Pre-sieve
    uint32_t my_byte_start = tid << 8;
    uint64_t my_abs_byte = seg_byte_base + (uint64_t)my_byte_start;
    constexpr uint32_t P0 = 1001u, P1 = 7429u, P2 = 899u, P3 = 1517u, P4 = 2021u, P5 = 3127u, P6 = 4087u;
    uint32_t o0 = (uint32_t)(my_abs_byte % P0);
    uint32_t o1 = (uint32_t)(my_abs_byte % P1);
    uint32_t o2 = (uint32_t)(my_abs_byte % P2);
    uint32_t o3 = (uint32_t)(my_abs_byte % P3);
    uint32_t o4 = (uint32_t)(my_abs_byte % P4);
    uint32_t o5 = (uint32_t)(my_abs_byte % P5);
    uint32_t o6 = (uint32_t)(my_abs_byte % P6);
    uint8_t *s_sieve_u8 = reinterpret_cast<uint8_t *>(s_sieve);
    uint32_t my_word_start = tid << 6;
    #pragma unroll 4
    for (uint32_t w = 0; w < 64u; w++) {
        uint32_t packed = 0u;
        #pragma unroll
        for (uint32_t k = 0; k < 4u; k++) {
            uint8_t m = load_presieve_byte(presieve_flat, 0, o0)
                      | load_presieve_byte(presieve_flat, 1, o1)
                      | load_presieve_byte(presieve_flat, 2, o2)
                      | load_presieve_byte(presieve_flat, 3, o3)
                      | load_presieve_byte(presieve_flat, 4, o4)
                      | load_presieve_byte(presieve_flat, 5, o5)
                      | load_presieve_byte(presieve_flat, 6, o6);
            packed |= ((uint32_t)m << (k << 3));
            if (++o0 == P0) o0 = 0;
            if (++o1 == P1) o1 = 0;
            if (++o2 == P2) o2 = 0;
            if (++o3 == P3) o3 = 0;
            if (++o4 == P4) o4 = 0;
            if (++o5 == P5) o5 = 0;
            if (++o6 == P6) o6 = 0;
        }
        s_sieve[my_word_start + w] = packed;
    }
    __syncthreads();
    uint64_t c1 = clock64();

    // Step 2: Tier 1a
    uint64_t my_int_start = my_abs_byte * 30ULL;
    for (uint32_t pi = p_tier1a_begin; pi < p_tier1a_end; pi++) {
        PrimeEntry pe = primes[pi];
        uint32_t p = pe.p;
        uint32_t pq = pe.pq_cls >> 3;
        uint32_t p_cls = pe.pq_cls & 7u;
        uint64_t st = init_prime_wheel_state_barrett(p, pe.inv, my_int_start);
        uint64_t abs_byte = st >> 3;
        uint32_t w = (uint32_t)(st & 7u);
        if (abs_byte < my_abs_byte) continue;
        uint64_t rel = abs_byte - my_abs_byte;
        while (rel < 256ULL) {
            s_sieve_u8[my_byte_start + (uint32_t)rel] |= c_mask_lut[p_cls][w];
            rel += (uint64_t)pq * c_wheel_dq[w] + c_carry_lut[p_cls][w];
            w = (w + 1u) & 7u;
        }
    }
    __syncthreads();
    uint64_t c2 = clock64();

    // Step 3: Tier 1b
    for (uint32_t pi = p_tier1a_end + tid; pi < p_tier1b_end; pi += 256u) {
        PrimeEntry pe = primes[pi];
        uint32_t p = pe.p;
        uint32_t pq = pe.pq_cls >> 3;
        uint32_t p_cls = pe.pq_cls & 7u;
        uint64_t st = init_prime_wheel_state_barrett(p, pe.inv, seg_int_base);
        uint64_t abs_byte = st >> 3;
        uint32_t w = (uint32_t)(st & 7u);
        if (abs_byte < seg_byte_base) continue;
        uint64_t rel = abs_byte - seg_byte_base;
        while (rel < (uint64_t)SEG_BYTES) {
            uint32_t b = (uint32_t)rel;
            uint32_t bit = c_bit_lut[p_cls][w];
            atomicOr(&s_sieve[b >> 2], 1u << (((b & 3u) << 3) | bit));
            rel += (uint64_t)pq * c_wheel_dq[w] + c_carry_lut[p_cls][w];
            w = (w + 1u) & 7u;
        }
    }
    __syncthreads();
    uint64_t c3 = clock64();

    // Step 4: Bucket consume
    uint32_t sb_base = seg_id * SUBS_PER_SEG;
    for (uint32_t sb = 0; sb < SUBS_PER_SEG; sb++) {
        uint32_t gsb = sb_base + sb;
        uint32_t cnt = sub_counts[gsb];
        if (cnt > sub_bucket_cap) cnt = sub_bucket_cap;
        const uint16_t *bptr = sub_buckets + (uint64_t)gsb * (uint64_t)sub_bucket_cap;
        uint32_t word_base = sb << 11;
        uint32_t cnt_pairs = cnt >> 1;
        const uint32_t *bptr32 = reinterpret_cast<const uint32_t *>(bptr);
        for (uint32_t i = tid; i < cnt_pairs; i += 256u) {
            uint32_t pair = __ldg(&bptr32[i]);
            uint32_t h0 = pair & 0xFFFFu;
            uint32_t h1 = pair >> 16;
            atomicOr(&s_sieve[word_base + (h0 >> 5)], 1u << (h0 & 31u));
            atomicOr(&s_sieve[word_base + (h1 >> 5)], 1u << (h1 & 31u));
        }
    }
    __syncthreads();
    uint64_t c4 = clock64();

    // Step 6: Extract
    const uint64_t *s_sieve_u64 = reinterpret_cast<const uint64_t *>(s_sieve);
    uint32_t my_u64_start = tid << 5;
    uint32_t my_cnt = 0;
    for (uint32_t i = 0; i < 32u; i++) my_cnt += __popcll(~s_sieve_u64[my_u64_start + i]);
    __shared__ uint32_t s_warp_tot[8];
    uint32_t lane = tid & 31u, warp = tid >> 5, v = my_cnt;
    for (int off = 1; off < 32; off <<= 1) { uint32_t n = __shfl_up_sync(0xFFFFFFFFu, v, off); if (lane >= (uint32_t)off) v += n; }
    if (lane == 31u) s_warp_tot[warp] = v;
    __syncthreads();
    if (warp == 0) {
        uint32_t wt = (lane < 8u) ? s_warp_tot[lane] : 0u;
        for (int off = 1; off < 8; off <<= 1) { uint32_t n = __shfl_up_sync(0xFFFFFFFFu, wt, off); if (lane >= (uint32_t)off) wt += n; }
        if (lane < 8u) s_warp_tot[lane] = wt;
    }
    __syncthreads();
    uint32_t my_offset = ((warp == 0) ? 0u : s_warp_tot[warp - 1u]) + v - my_cnt;
    uint16_t *out_seg = seg_gaps_out + (uint64_t)seg_id * (uint64_t)seg_gap_cap;
    uint64_t first_p = 0, last_p = 0;
    uint32_t write_idx = my_offset;
    for (uint32_t i = 0; i < 32u; i++) {
        uint64_t pmask = ~s_sieve_u64[my_u64_start + i];
        uint64_t w_int_base = my_int_start + (uint64_t)i * 240ULL;
        while (pmask) {
            int b = __ffsll((long long)pmask) - 1;
            pmask &= (pmask - 1ULL);
            uint64_t p = w_int_base + (uint64_t)(b >> 3) * 30ULL + (uint64_t)c_wheel_r[b & 7];
            if (first_p == 0) first_p = p;
            else out_seg[write_idx++] = (uint16_t)((p - last_p) >> 1);
            last_p = p;
        }
    }
    __syncthreads();
    uint64_t c5 = clock64();

    if (tid == 0) {
        atomicAdd((unsigned long long *)&cycles_out[0], (unsigned long long)(c1 - c0));
        atomicAdd((unsigned long long *)&cycles_out[1], (unsigned long long)(c2 - c1));
        atomicAdd((unsigned long long *)&cycles_out[2], (unsigned long long)(c3 - c2));
        atomicAdd((unsigned long long *)&cycles_out[3], (unsigned long long)(c4 - c3));
        atomicAdd((unsigned long long *)&cycles_out[4], (unsigned long long)(c5 - c4));
    }
}

int main() {
    WheelTables wt = build_wheel_tables();
    PresieveData pd = build_presieve_tables();
    auto bp = generate_base_primes(320000000u);
    CUDA_CHECK(cudaSetDevice(0));
    upload_wheel_constants(wt, pd);

    std::vector<PrimeEntry> h_pe;
    for (uint32_t p : bp) {
        if (p <= 5) continue;
        h_pe.push_back({p, ((p / 30u) << 3) | MOD30_TO_BIT[p % 30u], barrett_inv64(p)});
    }
    uint32_t n_seg = 4096, num_subs = n_seg * 8, sub_cap = 65536;
    PrimeEntry *d_p; uint8_t *d_ps; uint16_t *d_sb, *d_sg; uint32_t *d_sc, *d_ov;
    SegmentMeta *d_sm; uint64_t *d_cyc;
    CUDA_CHECK(cudaMalloc(&d_p, h_pe.size() * sizeof(PrimeEntry)));
    CUDA_CHECK(cudaMemcpy(d_p, h_pe.data(), h_pe.size() * sizeof(PrimeEntry), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMalloc(&d_ps, pd.flat.size()));
    CUDA_CHECK(cudaMemcpy(d_ps, pd.flat.data(), pd.flat.size(), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMalloc(&d_sb, (size_t)num_subs * sub_cap * 2));
    CUDA_CHECK(cudaMalloc(&d_sc, num_subs * 4));
    CUDA_CHECK(cudaMalloc(&d_ov, 4));
    CUDA_CHECK(cudaMalloc(&d_sg, (size_t)n_seg * 100000 * 2));
    CUDA_CHECK(cudaMalloc(&d_sm, n_seg * sizeof(SegmentMeta)));
    CUDA_CHECK(cudaMalloc(&d_cyc, 5 * 8));

    uint32_t b1a = 0; while (h_pe[b1a].p <= 67) b1a++;
    uint32_t e1a = b1a; while (h_pe[e1a].p <= 512) e1a++;
    uint32_t e1b = e1a; while (h_pe[e1b].p <= 500000) e1b++;
    uint32_t eall = e1b; while (eall < h_pe.size() && h_pe[eall].p <= 316227766u) eall++;

    uint64_t L = (100000000000000000ULL / SEG_INTS) * SEG_INTS;
    CUDA_CHECK(cudaMemset(d_sc, 0, num_subs * 4));
    CUDA_CHECK(cudaMemset(d_ov, 0, 4));
    CUDA_CHECK(cudaMemset(d_cyc, 0, 40));
    bucket_scatter_kernel<<<132*32, 256>>>(d_p, e1b, eall, L/30, num_subs, sub_cap, d_sb, d_sc, d_ov);
    CUDA_CHECK(cudaDeviceSynchronize());
    sieve_profile_kernel<<<n_seg, 256>>>(d_ps, d_p, b1a, e1a, e1b, L/30, L + (uint64_t)n_seg*SEG_INTS,
                                         d_sb, d_sc, sub_cap, 100000, d_sg, d_sm, d_cyc);
    CUDA_CHECK(cudaDeviceSynchronize());
    uint64_t hc[5];
    CUDA_CHECK(cudaMemcpy(hc, d_cyc, 40, cudaMemcpyDeviceToHost));
    uint64_t tot = hc[0]+hc[1]+hc[2]+hc[3]+hc[4];
    printf("Sieve internal cycle breakdown (P_priv=512, P_cut=500K at 10^17):\n");
    printf("  1. Pre-sieve init : %5.1f%%\n", 100.0*hc[0]/tot);
    printf("  2. Tier 1a (<=512): %5.1f%%\n", 100.0*hc[1]/tot);
    printf("  3. Tier 1b (<=500K):%5.1f%%\n", 100.0*hc[2]/tot);
    printf("  4. Bucket consume : %5.1f%%\n", 100.0*hc[3]/tot);
    printf("  5. Gap extraction : %5.1f%%\n", 100.0*hc[4]/tot);
    return 0;
}
