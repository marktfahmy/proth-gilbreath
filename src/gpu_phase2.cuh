#pragma once
#include "common.h"
#include <cuda_runtime.h>
#include <cuda_fp16.h>
#include <stdint.h>

// ============================================================================
// Phase 2 Geometry — Fast 2-Pass Hopper Signed half2 + Full-Row F_2 Sparse
//
// Pass 2A (100% of primes, pure registers, 0 SMEM, 0 __syncthreads()):
//   - Block width B_OUT = 1,024, S0 = 256 -> B_IN = 1,280 = 32 threads x 40 half2 regs
//   - 1 warp processes 2 independent 1,024-prime blocks in low/high lanes of half2
//   - Emits block_active257[b] = 1 iff any entry in [1024*b, 1024*(b+1)) has |z_257| > 1
//   - Any block b where block_active257[b..b+4] are ALL 0 (and 1024*(b+5) <= total_gaps)
//     is 100% mathematically certified binary for ALL K in [257, 4353]!
//
// Pass 2B (ONLY ~15-20% of blocks near an active row-257 island!):
//   - TILE_OUT = 1,024, HALO_W = 4,096, S0 = 256 (= 4 * 64 -> exact 1-XOR F_2 jump!)
//   - AFTER_S0 = 5,120 (= 80 uint64_t words = 8 sub-tiles x 640)
//   - TILE_IN  = 5,376 (= 84 uint64_t words)
//   - 128 threads/CTA (4 warps x 2 lanes x 28 half2 regs/thread), ~25 KiB SMEM -> 8 CTAs/SM!
//   - Sparse loop: 80 words on 128 threads (1 word/thread, zero loop!) starting at s=256!
// ============================================================================
static constexpr uint32_t P2_HALO_W    = 4096u;
static constexpr uint32_t P2_TILE_OUT  = 16384u; // for legacy/test dense kernel
static constexpr uint32_t P2_S0_DENSE  = 64u;
static constexpr uint32_t P2_AFTER_S0  = P2_TILE_OUT + P2_HALO_W;         // 20,480
static constexpr uint32_t P2_TILE_IN   = P2_AFTER_S0 + P2_S0_DENSE;       // 20,544
static constexpr uint32_t P2_WORDS     = P2_AFTER_S0 >> 6;                // 320
static constexpr uint32_t P2_P_WORDS   = P2_TILE_IN >> 6;                 // 321

// Fast 2-Pass constants
static constexpr uint32_t P2B_TILE_OUT = 1024u;
static constexpr uint32_t P2B_S0       = 256u;                            // 2^8 = 4 * 64
static constexpr uint32_t P2B_AFTER_S0 = P2B_TILE_OUT + P2_HALO_W;        // 5,120 = 80 words
static constexpr uint32_t P2B_TILE_IN  = P2B_AFTER_S0 + P2B_S0;           // 5,376 = 84 words
static constexpr uint32_t P2B_WORDS    = P2B_AFTER_S0 >> 6;               // 80
static constexpr uint32_t P2B_P_WORDS  = P2B_TILE_IN >> 6;                // 84
static constexpr uint32_t P2A_LOOKAHEAD = 4u; // check b..b+4 = 5,120 primes >= 1024 + 4096

struct Phase2TileResult {
    uint32_t k_window;     // First binary row k (>=1, h_1 is row 1) of valid window
    uint32_t core_max_k;   // Exact Odlyzko G over core (clamped <=257 in 2-pass fast path)
    uint32_t unresolved;   // 1 if did not settle within max_k_limit
    uint32_t overflow;     // 1 if any input half-gap > 2048
};

// ============================================================================
// Pass 2A: Pure-Register Signed half2 Warp Screen (S0 = 256 or 384, 0 SMEM, 0 spills!)
// Each warp (32 threads) processes 2 blocks of 1,024 primes in low/high lanes.
//   - S0 = 256 (REGS = 40): B_IN = 1,280 -> exact G for G > 257 (used < 10^11 & tests)
//   - S0 = 384 (REGS = 44): B_IN = 1,408 -> cuts Pass 2B active blocks from ~14.8% to ~0.5%
//     (2x faster Phase 2 at 10^17..10^18; exact G for all G > 385, i.e., all X >= 10^11!)
// ============================================================================
template <uint32_t S0, uint32_t REGS_PER_THREAD>
__global__ void __launch_bounds__(128, 4)
phase2_pass2a_screen_kernel(
    const uint16_t *__restrict__ h1_all,
    uint64_t total_gaps,
    uint32_t num_blocks,            // ceil(total_gaps / 1024)
    uint8_t  *__restrict__ block_active,
    uint32_t *__restrict__ overflow_flag)
{
    static constexpr uint32_t B_OUT = P2B_TILE_OUT; // 1,024
    static constexpr uint32_t B_IN  = B_OUT + S0;   // 32 * REGS_PER_THREAD
    const uint32_t global_warp = (blockIdx.x * blockDim.x + threadIdx.x) >> 5;
    const uint32_t lane = threadIdx.x & 31u;

    const uint32_t b_lo = global_warp * 2u;
    const uint32_t b_hi = b_lo + 1u;
    if (b_lo >= num_blocks) return;

    const uint64_t start_lo = (uint64_t)b_lo * (uint64_t)B_OUT;
    const uint64_t start_hi = (uint64_t)b_hi * (uint64_t)B_OUT;

    // If either block lacks full B_IN inputs, flag active so Pass 2B handles exact boundary!
    const bool full_lo = (start_lo + (uint64_t)B_IN <= total_gaps);
    const bool full_hi = (b_hi < num_blocks) && (start_hi + (uint64_t)B_IN <= total_gaps);

    if (!full_lo && !full_hi) {
        if (lane == 0u) {
            block_active[b_lo] = 1u;
            if (b_hi < num_blocks) block_active[b_hi] = 1u;
        }
        return;
    }

    half2 r[REGS_PER_THREAD];
    uint32_t ovf = 0u;
    const uint64_t off_base = (uint64_t)lane * (uint64_t)REGS_PER_THREAD;

    #pragma unroll
    for (int j = 0; j < (int)REGS_PER_THREAD; j++) {
        uint16_t vlo = full_lo ? __ldg(&h1_all[start_lo + off_base + (uint64_t)j]) : 0u;
        uint16_t vhi = full_hi ? __ldg(&h1_all[start_hi + off_base + (uint64_t)j]) : 0u;
        if (vlo > 2048u || vhi > 2048u) ovf = 1u;
        r[j] = __halves2half2(__ushort2half_rn(vlo), __ushort2half_rn(vhi));
    }
    if (__any_sync(0xFFFFFFFFu, ovf != 0u)) {
        if (lane == 0u) atomicOr(overflow_flag, 1u);
    }

    // S0 exact signed half2 steps purely in registers (zero SMEM, zero barriers, zero spills!)
    #pragma unroll 1
    for (int step = 0; step < (int)S0; step++) {
        uint32_t r0_raw = *reinterpret_cast<uint32_t *>(&r[0]);
        uint32_t next0_raw = __shfl_down_sync(0xFFFFFFFFu, r0_raw, 1);
        half2 next0 = *reinterpret_cast<half2 *>(&next0_raw);

        #pragma unroll
        for (int j = 0; j < (int)REGS_PER_THREAD - 1; j++) {
            r[j] = __hsub2(__habs2(r[j]), __habs2(r[j + 1]));
        }
        r[REGS_PER_THREAD - 1] = __hsub2(__habs2(r[REGS_PER_THREAD - 1]), __habs2(next0));
    }

    // Check valid outputs: sub_pos = lane*REGS_PER_THREAD + j < 1024!
    uint32_t or_valid = 0u;
    constexpr uint32_t full_lanes = B_OUT / REGS_PER_THREAD;
    constexpr uint32_t rem_j      = B_OUT % REGS_PER_THREAD;
    if (lane < full_lanes) {
        #pragma unroll
        for (int j = 0; j < (int)REGS_PER_THREAD; j++) {
            or_valid |= *reinterpret_cast<uint32_t *>(&r[j]);
        }
    } else if (rem_j > 0u && lane == full_lanes) {
        #pragma unroll
        for (int j = 0; j < (int)rem_j; j++) {
            or_valid |= *reinterpret_cast<uint32_t *>(&r[j]);
        }
    }

    int act_lo = __any_sync(0xFFFFFFFFu, (or_valid & 0x00004000u) != 0u);
    int act_hi = __any_sync(0xFFFFFFFFu, (or_valid & 0x40000000u) != 0u);

    if (lane == 0u) {
        block_active[b_lo] = (!full_lo || act_lo) ? 1u : 0u;
        if (b_hi < num_blocks) {
            block_active[b_hi] = (!full_hi || act_hi) ? 1u : 0u;
        }
    }
}

// ============================================================================
// Compact list of blocks needing Pass 2B:
// Block b needs Pass 2B iff ANY of block_active257[b..b+4] is nonzero OR
// fewer than 5,120 gaps exist after 1024*b (final boundary blocks).
// ============================================================================
__global__ void build_pass2b_queue_kernel(
    const uint8_t *__restrict__ block_active257,
    uint32_t num_core_blocks,    // blocks covering core [0, core_gap_count)
    uint32_t num_total_blocks,   // blocks covering total_gaps
    uint32_t *__restrict__ queue_out,
    uint32_t *__restrict__ queue_count)
{
    uint32_t b = blockIdx.x * blockDim.x + threadIdx.x;
    if (b >= num_core_blocks) return;

    bool need = false;
    if (b + P2A_LOOKAHEAD >= num_total_blocks) {
        need = true;
    } else {
        #pragma unroll
        for (uint32_t d = 0; d <= P2A_LOOKAHEAD; d++) {
            if (block_active257[b + d]) { need = true; break; }
        }
    }
    if (need) {
        uint32_t pos = atomicAdd(queue_count, 1u);
        queue_out[pos] = b;
    }
}

// ============================================================================
// Pass 2B: Compact Exact Signed half2 (S0=256) + Full-Row F_2 Parity Sparse
// Runs ONLY on queued active blocks (~15-20% of blocks)!
// 128 threads/CTA (4 warps), 25 KiB SMEM -> up to 8 CTAs/SM!
// Sparse loop operates on only 80 uint64_t words (1 word/thread, zero inner word loop!)
// ============================================================================
__global__ void __launch_bounds__(128, 6)
phase2_pass2b_sparse256_kernel(
    const uint16_t *__restrict__ h1_all,
    uint64_t total_gaps,
    uint64_t core_gap_count,
    const uint32_t *__restrict__ active_block_ids,
    uint32_t num_active_blocks,
    uint32_t max_k_limit,
    Phase2TileResult *__restrict__ results_out)
{
    __shared__ uint16_t s_val[2][P2B_TILE_IN];     // 21,504 B
    __shared__ uint64_t s_P[P2B_P_WORDS + 4u];     //    704 B (88 words)
    __shared__ uint64_t s_B[2][P2B_WORDS + 1u];    //  1,296 B
    __shared__ uint64_t s_act[2][P2B_WORDS + 1u];  //  1,296 B
    // Total SMEM = 24.8 KiB -> 8 CTAs/SM!

    const uint32_t qidx = blockIdx.x;
    if (qidx >= num_active_blocks) return;

    const uint32_t tid = threadIdx.x;
    const uint32_t warp = tid >> 5;   // 0..3
    const uint32_t lane = tid & 31u;  // 0..31
    const uint32_t b = active_block_ids[qidx];
    const uint64_t tile_start = (uint64_t)b * (uint64_t)P2B_TILE_OUT;
    if (tile_start >= total_gaps) {
        if (tid == 0u) results_out[qidx] = {1u, 1u, 0u, 0u};
        return;
    }

    const uint64_t rem = total_gaps - tile_start;
    const uint32_t tile_in_len = (rem > (uint64_t)P2B_TILE_IN) ? P2B_TILE_IN : (uint32_t)rem;
    const uint64_t core_rem = (tile_start < core_gap_count) ? (core_gap_count - tile_start) : 0ULL;
    const uint32_t core_len = (core_rem > (uint64_t)P2B_TILE_OUT) ? P2B_TILE_OUT : (uint32_t)core_rem;

    // Step 1: Load h1 into s_val[0], validate <= 2048
    uint32_t local_ovf = 0u;
    for (uint32_t i = tid; i < P2B_TILE_IN; i += 128u) {
        uint16_t v = (i < tile_in_len) ? __ldg(&h1_all[tile_start + i]) : 0u;
        if (v > 2048u) local_ovf = 1u;
        s_val[0][i] = v;
    }
    if (__syncthreads_or((int)local_ovf)) {
        if (tid == 0u) results_out[qidx] = {0u, 0u, 1u, 1u};
        return;
    }

    // Fallback for tiny final tiles <= 256 elements (exact SMEM dense)
    if (tile_in_len <= P2B_S0) {
        uint32_t core_max_k = 1u, k_window = 0u, unresolved = 1u;
        int cur = 0;
        for (uint32_t s = 0; s < tile_in_len && s <= max_k_limit; s++) {
            uint32_t row_k = s + 1u;
            uint32_t vlen = tile_in_len - s;
            uint32_t clim = (core_len < vlen) ? core_len : vlen;
            uint32_t la = 0u, lc = 0u;
            for (uint32_t i = tid; i < vlen; i += 128u) {
                if (s_val[cur][i] > 1u) {
                    la = 1u;
                    if (i < clim) lc = 1u;
                }
            }
            int any_g = __syncthreads_or((int)la);
            int cor_g = __syncthreads_or((int)lc);
            if (cor_g) core_max_k = row_k + 1u;
            if (!any_g) { k_window = row_k; unresolved = 0u; break; }
            if (vlen <= 1u) break;
            int nxt = cur ^ 1;
            for (uint32_t i = tid; i < vlen - 1u; i += 128u) {
                int d = (int)s_val[cur][i] - (int)s_val[cur][i + 1u];
                s_val[nxt][i] = (uint16_t)(d < 0 ? -d : d);
            }
            __syncthreads();
            cur = nxt;
        }
        if (tid == 0u) results_out[qidx] = {k_window, core_max_k, unresolved, 0u};
        return;
    }

    // Step 2: Seed EXACT full-row parity P from ALL integer half-gaps BEFORE FP16 conversion,
    //         then jump exactly S0 = 256 = 4*64 steps: B[w] = P[w] ^ P[w + 4]!
    if (tid < P2B_P_WORDS) {
        uint64_t pw = 0ULL;
        uint32_t base = tid << 6;
        #pragma unroll 8
        for (uint32_t bit = 0; bit < 64u; bit++) {
            pw |= ((uint64_t)(s_val[0][base + bit] & 1u) << bit);
        }
        s_P[tid] = pw;
    } else if (tid < P2B_P_WORDS + 4u) {
        s_P[tid] = 0ULL;
    }
    __syncthreads();

    uint32_t valid_len = tile_in_len - P2B_S0;
    uint32_t nw = (valid_len + 63u) >> 6;
    if (tid < P2B_WORDS) {
        uint64_t bw = (tid < nw) ? (s_P[tid] ^ s_P[tid + 4u]) : 0ULL;
        if (tid == nw - 1u) {
            uint32_t rbits = valid_len & 63u;
            if (rbits != 0u) bw &= ((1ULL << rbits) - 1ULL);
        }
        s_B[0][tid] = bw;
        s_act[0][tid] = 0ULL;
    } else if (tid == P2B_WORDS) {
        s_B[0][P2B_WORDS] = 0ULL;
        s_act[0][P2B_WORDS] = 0ULL;
    }

    // Step 3: Dense Signed half2 Register-Tiled Wavefront for S0 = 256 steps
    // 4 warps x 2 lanes = 8 sub-tiles of 640 outputs (+ 256 halo = 896 = 32 x 28 regs!)
    const uint32_t base_lo = (2u * warp) * 640u + lane * 28u;
    const uint32_t base_hi = (2u * warp + 1u) * 640u + lane * 28u;
    half2 r[28];
    #pragma unroll
    for (int j = 0; j < 28; j++) {
        uint32_t ilo = base_lo + (uint32_t)j;
        uint32_t ihi = base_hi + (uint32_t)j;
        r[j] = __halves2half2(
            __ushort2half_rn((ilo < P2B_TILE_IN) ? s_val[0][ilo] : (uint16_t)0u),
            __ushort2half_rn((ihi < P2B_TILE_IN) ? s_val[0][ihi] : (uint16_t)0u));
    }
    __syncthreads();

    #pragma unroll 4
    for (int step = 0; step < (int)P2B_S0; step++) {
        uint32_t r0_raw = *reinterpret_cast<uint32_t *>(&r[0]);
        uint32_t next0_raw = __shfl_down_sync(0xFFFFFFFFu, r0_raw, 1);
        half2 next0 = *reinterpret_cast<half2 *>(&next0_raw);
        #pragma unroll
        for (int j = 0; j < 27; j++) {
            r[j] = __hsub2(__habs2(r[j]), __habs2(r[j + 1]));
        }
        r[27] = __hsub2(__habs2(r[27]), __habs2(next0));
    }

    // Step 4: Unpack active entries (> 1) at row 257 (s = 256)
    uint32_t local_any = 0u, local_core = 0u;
    uint32_t core_lim256 = (core_len < valid_len) ? core_len : valid_len;
    uint32_t *s_act0_u32 = reinterpret_cast<uint32_t *>(s_act[0]);

    #pragma unroll
    for (int j = 0; j < 28; j++) {
        uint32_t sub_pos = lane * 28u + (uint32_t)j;
        if (sub_pos < 640u) {
            uint32_t raw = *reinterpret_cast<uint32_t *>(&r[j]);
            uint16_t raw_lo = (uint16_t)(raw & 0xFFFFu);
            uint16_t raw_hi = (uint16_t)(raw >> 16);

            uint32_t idx_lo = (2u * warp) * 640u + sub_pos;
            if (idx_lo < valid_len && (raw_lo & 0x4000u)) {
                half h = *reinterpret_cast<half *>(&raw_lo);
                s_val[0][idx_lo] = __half2ushort_rn(__habs(h));
                atomicOr(&s_act0_u32[idx_lo >> 5], 1u << (idx_lo & 31u));
                local_any = 1u;
                if (idx_lo < core_lim256) local_core = 1u;
            }
            uint32_t idx_hi = (2u * warp + 1u) * 640u + sub_pos;
            if (idx_hi < valid_len && (raw_hi & 0x4000u)) {
                half h = *reinterpret_cast<half *>(&raw_hi);
                s_val[0][idx_hi] = __half2ushort_rn(__habs(h));
                atomicOr(&s_act0_u32[idx_hi >> 5], 1u << (idx_hi & 31u));
                local_any = 1u;
                if (idx_hi < core_lim256) local_core = 1u;
            }
        }
    }

    int any256 = __syncthreads_or((int)local_any);
    int core256 = __syncthreads_or((int)local_core);
    if (!any256) {
        if (tid == 0u) results_out[qidx] = {P2B_S0 + 1u, P2B_S0 + 1u, 0u, 0u};
        return;
    }

    // Step 5: Exact Sparse Active-Set Completion in SMEM (only 80 words on 128 threads!)
    uint32_t core_max_k = core256 ? (P2B_S0 + 2u) : (P2B_S0 + 1u);
    uint32_t k_window = 0u;
    uint32_t unresolved = 1u;
    int cur = 0;

    for (uint32_t s = P2B_S0; s < max_k_limit; s++) {
        if (valid_len <= 1u) break;
        uint32_t next_valid_len = valid_len - 1u;
        uint32_t nw_cur = (valid_len + 63u) >> 6;
        uint32_t nw_nxt = (next_valid_len + 63u) >> 6;
        uint32_t next_row_k = s + 2u;
        uint32_t core_lim = (core_len < next_valid_len) ? core_len : next_valid_len;
        int nxt = cur ^ 1;

        uint32_t l_any = 0u, l_core = 0u;
        if (tid < nw_nxt) {
            uint32_t w = tid;
            uint64_t a_cur = s_act[cur][w];
            uint64_t a_hi  = (w + 1u < nw_cur) ? s_act[cur][w + 1u] : 0ULL;
            uint64_t b_cur = s_B[cur][w];
            uint64_t b_hi  = (w + 1u < nw_cur) ? s_B[cur][w + 1u] : 0ULL;

            uint64_t b_nxt = b_cur ^ ((b_cur >> 1) | (b_hi << 63));
            uint64_t cand = a_cur | (a_cur >> 1) | (a_hi << 63);

            if (w == nw_nxt - 1u) {
                uint32_t rbits = next_valid_len & 63u;
                if (rbits != 0u) {
                    uint64_t mask = (1ULL << rbits) - 1ULL;
                    b_nxt &= mask;
                    cand &= mask;
                }
            }
            s_B[nxt][w] = b_nxt;

            uint64_t new_act = 0ULL;
            while (cand) {
                int bit = __ffsll((long long)cand) - 1;
                cand &= (cand - 1ULL);
                uint32_t i = (w << 6) + (uint32_t)bit;

                uint16_t pa = ((a_cur >> bit) & 1ULL)
                              ? s_val[cur][i]
                              : (uint16_t)((b_cur >> bit) & 1ULL);
                uint32_t i1 = i + 1u;
                uint16_t pb = (bit < 63)
                              ? (((a_cur >> (bit + 1)) & 1ULL) ? s_val[cur][i1] : (uint16_t)((b_cur >> (bit + 1)) & 1ULL))
                              : ((a_hi & 1ULL) ? s_val[cur][i1] : (uint16_t)(b_hi & 1ULL));

                int diff = (int)pa - (int)pb;
                uint16_t nv = (uint16_t)(diff < 0 ? -diff : diff);
                if (nv > 1u) {
                    s_val[nxt][i] = nv;
                    new_act |= (1ULL << bit);
                }
            }
            s_act[nxt][w] = new_act;

            if (new_act != 0ULL) {
                l_any = 1u;
                uint32_t word_base = w << 6;
                if (word_base < core_lim) {
                    uint32_t end_bit = core_lim - word_base;
                    uint64_t core_mask = (end_bit >= 64u) ? ~0ULL : ((1ULL << end_bit) - 1ULL);
                    if (new_act & core_mask) l_core = 1u;
                }
            }
        } else if (tid == nw_nxt && nw_nxt < P2B_WORDS) {
            s_act[nxt][nw_nxt] = 0ULL;
            s_B[nxt][nw_nxt] = 0ULL;
        }

        int any_nxt = __syncthreads_or((int)l_any);
        int core_nxt = __syncthreads_or((int)l_core);
        if (core_nxt) core_max_k = next_row_k + 1u;
        if (!any_nxt) {
            k_window = next_row_k;
            unresolved = 0u;
            break;
        }
        cur = nxt;
        valid_len = next_valid_len;
    }

    if (tid == 0u) results_out[qidx] = {k_window, core_max_k, unresolved, 0u};
}

// ============================================================================
// Reference GPU Dense uint16_t Kernel (for bit-exact validation)
// ============================================================================
__global__ void phase2_dense_u16_kernel(
    const uint16_t *__restrict__ h1_all,
    uint64_t total_gaps,
    uint64_t core_gap_count,
    uint32_t max_k_limit,
    Phase2TileResult *__restrict__ tile_results)
{
    __shared__ uint16_t s_buf[2][P2_TILE_IN];
    const uint32_t tid = threadIdx.x;
    const uint32_t tile_id = blockIdx.x;
    const uint64_t tile_start = (uint64_t)tile_id * (uint64_t)P2_TILE_OUT;
    if (tile_start >= total_gaps) return;

    uint64_t rem = total_gaps - tile_start;
    uint32_t tile_in_len = (rem > (uint64_t)P2_TILE_IN) ? P2_TILE_IN : (uint32_t)rem;
    uint64_t core_rem = (tile_start < core_gap_count) ? (core_gap_count - tile_start) : 0ULL;
    uint32_t core_len = (core_rem > (uint64_t)P2_TILE_OUT) ? P2_TILE_OUT : (uint32_t)core_rem;

    uint32_t local_ovf = 0u;
    for (uint32_t i = tid; i < tile_in_len; i += blockDim.x) {
        uint16_t v = h1_all[tile_start + i];
        if (v > 2048u) local_ovf = 1u;
        s_buf[0][i] = v;
    }
    if (__syncthreads_or((int)local_ovf)) {
        if (tid == 0) tile_results[tile_id] = {0u, 0u, 1u, 1u};
        return;
    }

    uint32_t core_max_k = 1u, k_window = 0u, unresolved = 1u;
    int cur = 0;
    for (uint32_t s = 0; s <= max_k_limit; s++) {
        uint32_t row_k = s + 1u;
        if (s >= tile_in_len) break;
        uint32_t valid_len = tile_in_len - s;
        uint32_t core_lim = (core_len < valid_len) ? core_len : valid_len;
        uint32_t la = 0u, lc = 0u;
        for (uint32_t i = tid; i < valid_len; i += blockDim.x) {
            if (s_buf[cur][i] > 1u) {
                la = 1u;
                if (i < core_lim) lc = 1u;
            }
        }
        int any_gt1 = __syncthreads_or((int)la);
        int core_gt1 = __syncthreads_or((int)lc);
        if (core_gt1) core_max_k = row_k + 1u;
        if (!any_gt1) { k_window = row_k; unresolved = 0u; break; }
        if (s == max_k_limit || valid_len <= 1u) break;
        int nxt = cur ^ 1;
        uint32_t nlen = valid_len - 1u;
        for (uint32_t i = tid; i < nlen; i += blockDim.x) {
            int d = (int)s_buf[cur][i] - (int)s_buf[cur][i + 1u];
            s_buf[nxt][i] = (uint16_t)(d < 0 ? -d : d);
        }
        __syncthreads();
        cur = nxt;
    }
    if (tid == 0) tile_results[tile_id] = {k_window, core_max_k, unresolved, 0u};
}

// ============================================================================
// Single-Pass S0=64 Reference Sparse Kernel (kept for row-65 unit test!)
// ============================================================================
__global__ void __launch_bounds__(256, 2)
phase2_half2_sparse64_kernel(
    const uint16_t *__restrict__ h1_all,
    uint64_t total_gaps,
    uint64_t core_gap_count,
    uint32_t max_k_limit,
    Phase2TileResult *__restrict__ tile_results,
    uint16_t *__restrict__ debug_row65_out = nullptr)
{
    __shared__ uint16_t s_val[2][P2_TILE_IN];
    __shared__ uint64_t s_P[P2_P_WORDS + 1u];
    __shared__ uint64_t s_B[2][P2_WORDS + 1u];
    __shared__ uint64_t s_act[2][P2_WORDS + 1u];

    const uint32_t tid = threadIdx.x, warp = tid >> 5, lane = tid & 31u;
    const uint32_t tile_id = blockIdx.x;
    const uint64_t tile_start = (uint64_t)tile_id * (uint64_t)P2_TILE_OUT;
    if (tile_start >= total_gaps) return;
    uint64_t rem = total_gaps - tile_start;
    uint32_t tile_in_len = (rem > (uint64_t)P2_TILE_IN) ? P2_TILE_IN : (uint32_t)rem;
    uint64_t core_rem = (tile_start < core_gap_count) ? (core_gap_count - tile_start) : 0ULL;
    uint32_t core_len = (core_rem > (uint64_t)P2_TILE_OUT) ? P2_TILE_OUT : (uint32_t)core_rem;

    uint32_t local_ovf = 0u;
    for (uint32_t i = tid; i < P2_TILE_IN; i += 256u) {
        uint16_t v = (i < tile_in_len) ? h1_all[tile_start + i] : 0u;
        if (v > 2048u) local_ovf = 1u;
        s_val[0][i] = v;
    }
    if (__syncthreads_or((int)local_ovf)) {
        if (tid == 0) tile_results[tile_id] = {0u, 0u, 1u, 1u};
        return;
    }

    for (uint32_t w = tid; w < P2_P_WORDS; w += 256u) {
        uint64_t pword = 0ULL;
        uint32_t base = w << 6;
        #pragma unroll 8
        for (uint32_t b = 0; b < 64u; b++) pword |= ((uint64_t)(s_val[0][base + b] & 1u) << b);
        s_P[w] = pword;
    }
    if (tid == 0) s_P[P2_P_WORDS] = 0ULL;
    __syncthreads();

    uint32_t valid_len = tile_in_len - P2_S0_DENSE;
    uint32_t nw = (valid_len + 63u) >> 6;
    for (uint32_t w = tid; w < P2_WORDS; w += 256u) {
        uint64_t bw = (w < nw) ? (s_P[w] ^ s_P[w + 1u]) : 0ULL;
        if (w == nw - 1u) { uint32_t rb = valid_len & 63u; if (rb) bw &= ((1ULL << rb) - 1ULL); }
        s_B[0][w] = bw; s_act[0][w] = 0ULL;
    }
    if (tid == 0) { s_B[0][P2_WORDS] = 0ULL; s_act[0][P2_WORDS] = 0ULL; }

    const uint32_t base_lo = (2u * warp) * 1280u + lane * 42u;
    const uint32_t base_hi = (2u * warp + 1u) * 1280u + lane * 42u;
    half2 r[42];
    #pragma unroll
    for (int j = 0; j < 42; j++) {
        uint32_t ilo = base_lo + (uint32_t)j, ihi = base_hi + (uint32_t)j;
        r[j] = __halves2half2(__ushort2half_rn((ilo < P2_TILE_IN) ? s_val[0][ilo] : 0u),
                              __ushort2half_rn((ihi < P2_TILE_IN) ? s_val[0][ihi] : 0u));
    }
    __syncthreads();

    #pragma unroll 4
    for (int step = 0; step < (int)P2_S0_DENSE; step++) {
        uint32_t r0_raw = *reinterpret_cast<uint32_t *>(&r[0]);
        uint32_t next0_raw = __shfl_down_sync(0xFFFFFFFFu, r0_raw, 1);
        half2 next0 = *reinterpret_cast<half2 *>(&next0_raw);
        #pragma unroll
        for (int j = 0; j < 41; j++) r[j] = __hsub2(__habs2(r[j]), __habs2(r[j + 1]));
        r[41] = __hsub2(__habs2(r[41]), __habs2(next0));
    }

    uint32_t local_any = 0u, local_core = 0u;
    uint32_t core_lim64 = (core_len < valid_len) ? core_len : valid_len;
    uint32_t *s_act0_u32 = reinterpret_cast<uint32_t *>(s_act[0]);
    #pragma unroll
    for (int j = 0; j < 42; j++) {
        uint32_t sub_pos = lane * 42u + (uint32_t)j;
        if (sub_pos < 1280u) {
            uint32_t raw = *reinterpret_cast<uint32_t *>(&r[j]);
            uint16_t raw_lo = (uint16_t)(raw & 0xFFFFu), raw_hi = (uint16_t)(raw >> 16);
            uint32_t idx_lo = (2u * warp) * 1280u + sub_pos;
            if (idx_lo < valid_len) {
                if (debug_row65_out) { half h = *reinterpret_cast<half *>(&raw_lo); debug_row65_out[idx_lo] = __half2ushort_rn(__habs(h)); }
                if (raw_lo & 0x4000u) {
                    half h = *reinterpret_cast<half *>(&raw_lo); s_val[0][idx_lo] = __half2ushort_rn(__habs(h));
                    atomicOr(&s_act0_u32[idx_lo >> 5], 1u << (idx_lo & 31u));
                    local_any = 1u; if (idx_lo < core_lim64) local_core = 1u;
                }
            }
            uint32_t idx_hi = (2u * warp + 1u) * 1280u + sub_pos;
            if (idx_hi < valid_len) {
                if (debug_row65_out) { half h = *reinterpret_cast<half *>(&raw_hi); debug_row65_out[idx_hi] = __half2ushort_rn(__habs(h)); }
                if (raw_hi & 0x4000u) {
                    half h = *reinterpret_cast<half *>(&raw_hi); s_val[0][idx_hi] = __half2ushort_rn(__habs(h));
                    atomicOr(&s_act0_u32[idx_hi >> 5], 1u << (idx_hi & 31u));
                    local_any = 1u; if (idx_hi < core_lim64) local_core = 1u;
                }
            }
        }
    }
    int any64 = __syncthreads_or((int)local_any);
    int core64 = __syncthreads_or((int)local_core);
    if (!any64) { if (tid == 0) tile_results[tile_id] = {P2_S0_DENSE + 1u, P2_S0_DENSE + 1u, 0u, 0u}; return; }

    uint32_t core_max_k = core64 ? (P2_S0_DENSE + 2u) : (P2_S0_DENSE + 1u);
    uint32_t k_window = 0u, unresolved = 1u;
    int cur = 0;
    for (uint32_t s = P2_S0_DENSE; s < max_k_limit; s++) {
        if (valid_len <= 1u) break;
        uint32_t next_valid_len = valid_len - 1u;
        uint32_t nw_cur = (valid_len + 63u) >> 6, nw_nxt = (next_valid_len + 63u) >> 6;
        uint32_t next_row_k = s + 2u, core_lim = (core_len < next_valid_len) ? core_len : next_valid_len;
        int nxt = cur ^ 1;
        uint32_t l_any = 0u, l_core = 0u;
        for (uint32_t w = tid; w < nw_nxt; w += 256u) {
            uint64_t a_cur = s_act[cur][w], a_hi = (w + 1u < nw_cur) ? s_act[cur][w + 1u] : 0ULL;
            uint64_t b_cur = s_B[cur][w], b_hi = (w + 1u < nw_cur) ? s_B[cur][w + 1u] : 0ULL;
            uint64_t b_nxt = b_cur ^ ((b_cur >> 1) | (b_hi << 63));
            uint64_t cand = a_cur | (a_cur >> 1) | (a_hi << 63);
            if (w == nw_nxt - 1u) { uint32_t rb = next_valid_len & 63u; if (rb) { uint64_t m = (1ULL << rb) - 1ULL; b_nxt &= m; cand &= m; } }
            s_B[nxt][w] = b_nxt;
            uint64_t new_act = 0ULL;
            while (cand) {
                int bit = __ffsll((long long)cand) - 1; cand &= (cand - 1ULL);
                uint32_t i = (w << 6) + (uint32_t)bit, i1 = i + 1u;
                uint16_t pa = ((a_cur >> bit) & 1ULL) ? s_val[cur][i] : (uint16_t)((b_cur >> bit) & 1ULL);
                uint16_t pb = (bit < 63)
                              ? (((a_cur >> (bit + 1)) & 1ULL) ? s_val[cur][i1] : (uint16_t)((b_cur >> (bit + 1)) & 1ULL))
                              : ((a_hi & 1ULL) ? s_val[cur][i1] : (uint16_t)(b_hi & 1ULL));
                int d = (int)pa - (int)pb; uint16_t nv = (uint16_t)(d < 0 ? -d : d);
                if (nv > 1u) { s_val[nxt][i] = nv; new_act |= (1ULL << bit); }
            }
            s_act[nxt][w] = new_act;
            if (new_act != 0ULL) {
                l_any = 1u;
                uint32_t wb = w << 6;
                if (wb < core_lim) { uint32_t eb = core_lim - wb; uint64_t cm = (eb >= 64u) ? ~0ULL : ((1ULL << eb) - 1ULL); if (new_act & cm) l_core = 1u; }
            }
        }
        if (tid == 0 && nw_nxt < P2_WORDS) { s_act[nxt][nw_nxt] = 0ULL; s_B[nxt][nw_nxt] = 0ULL; }
        int any_nxt = __syncthreads_or((int)l_any), core_nxt = __syncthreads_or((int)l_core);
        if (core_nxt) core_max_k = next_row_k + 1u;
        if (!any_nxt) { k_window = next_row_k; unresolved = 0u; break; }
        cur = nxt; valid_len = next_valid_len;
    }
    if (tid == 0) tile_results[tile_id] = {k_window, core_max_k, unresolved, 0u};
}
