#pragma once
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <vector>

// ============================================================================
// Mod-30 Wheel Geometry (1 byte = 30 integers, 8 coprime residues)
// Bit b (0..7) of byte B represents integer 30*B + WHEEL_R[b].
// Bit value: 0 = prime candidate, 1 = composite.
// ============================================================================

static constexpr int WHEEL_MOD = 30;
static constexpr int WHEEL_PHI = 8;

static constexpr uint8_t WHEEL_R[8]  = {1, 7, 11, 13, 17, 19, 23, 29};
static constexpr uint8_t WHEEL_DQ[8] = {6, 4, 2, 4, 2, 4, 6, 2};

// Map r in [0..29] -> bit index 0..7 if gcd(r,30)==1, else 255
static constexpr uint8_t MOD30_TO_BIT[30] = {
    255, 0, 255, 255, 255, 255, 255, 1, 255, 255,
    255, 2, 255, 3,   255, 255, 255, 4, 255, 5,
    255, 255, 255, 6, 255, 255, 255, 255, 255, 7
};

// For prime p = 30*pq + WHEEL_R[p_cls] and multiplier q = 30*qq + WHEEL_R[w]:
//   m = p*q has residue (WHEEL_R[p_cls] * WHEEL_R[w]) % 30 = WHEEL_R[BIT_LUT[p_cls][w]].
// When q advances to q + WHEEL_DQ[w], m increases by p*WHEEL_DQ[w] = 30*pq*DQ[w] + R[p_cls]*DQ[w].
// Byte offset increases by: pq * DQ[w] + CARRY_LUT[p_cls][w].
struct WheelTables {
    uint8_t  bit_lut[8][8];
    uint8_t  carry_lut[8][8];
    uint8_t  mask_lut[8][8];
    uint32_t bit_packed[8];   // 8 x 4-bit nibbles per p_cls (register-resident, zero __constant__ serialization!)
    uint32_t carry_packed[8]; // 8 x 4-bit nibbles per p_cls
};

static constexpr uint32_t WHEEL_DQ_PACKED = 0x26424246u; // nibbles 0..7 = {6,4,2,4,2,4,6,2}

inline WheelTables build_wheel_tables() {
    WheelTables wt{};
    for (int pc = 0; pc < 8; pc++) {
        int pr = WHEEL_R[pc];
        uint32_t bp = 0u, cp = 0u;
        for (int w = 0; w < 8; w++) {
            int r0 = (pr * (int)WHEEL_R[w]) % 30;
            int w1 = (w + 1) & 7;
            int r1 = (pr * (int)WHEEL_R[w1]) % 30;
            int num = r0 + pr * (int)WHEEL_DQ[w] - r1;
            if (num % 30 != 0 || MOD30_TO_BIT[r0] == 255 || MOD30_TO_BIT[r1] == 255) {
                fprintf(stderr, "FATAL: Wheel table invariant failed at pc=%d w=%d\n", pc, w);
                exit(1);
            }
            uint8_t b = MOD30_TO_BIT[r0];
            uint8_t c = (uint8_t)(num / 30);
            wt.bit_lut[pc][w] = b;
            wt.mask_lut[pc][w] = (uint8_t)(1u << b);
            wt.carry_lut[pc][w] = c;
            bp |= ((uint32_t)b << (w << 2));
            cp |= ((uint32_t)c << (w << 2));
        }
        wt.bit_packed[pc] = bp;
        wt.carry_packed[pc] = cp;
    }
    return wt;
}

// ============================================================================
// Pre-sieve cyclic byte masks for primes 7..67 (7 compact tables, ~20.1 KB total)
// Table k has period P_k bytes (= 30*P_k integers). Entry i marks all bits
// corresponding to integers divisible by any prime in group k.
// ============================================================================
static constexpr int NUM_PRESIEVE_TABLES = 7;
static constexpr uint32_t PRESIEVE_PERIODS[NUM_PRESIEVE_TABLES] = {
    7u * 11u * 13u,    // 1001
    17u * 19u * 23u,   // 7429
    29u * 31u,         // 899
    37u * 41u,         // 1517
    43u * 47u,         // 2021
    53u * 59u,         // 3127
    61u * 67u          // 4087
};
static constexpr uint32_t PRESIEVE_MAX_PRIME = 67u;

struct PresieveData {
    std::vector<uint8_t>  flat;    // concatenated tables, each padded by +4 wrap bytes
    std::vector<uint32_t> flat32;  // pre-packed 4-byte sliding windows (length P per table, ~80 KB total)
    uint32_t offsets[NUM_PRESIEVE_TABLES];
    uint32_t offsets32[NUM_PRESIEVE_TABLES];
    uint32_t periods[NUM_PRESIEVE_TABLES];
};

inline PresieveData build_presieve_tables() {
    static const int groups[NUM_PRESIEVE_TABLES][3] = {
        {7, 11, 13},
        {17, 19, 23},
        {29, 31, 0},
        {37, 41, 0},
        {43, 47, 0},
        {53, 59, 0},
        {61, 67, 0}
    };
    PresieveData pd;
    uint32_t off = 0, off32 = 0;
    for (int g = 0; g < NUM_PRESIEVE_TABLES; g++) {
        uint32_t P = PRESIEVE_PERIODS[g];
        pd.offsets[g] = off;
        pd.offsets32[g] = off32;
        pd.periods[g] = P;
        std::vector<uint8_t> tbl(P + 4, 0);
        for (int idx = 0; idx < 3; idx++) {
            int p = groups[g][idx];
            if (p == 0) continue;
            for (uint32_t b = 0; b < P; b++) {
                uint8_t m = 0;
                for (int bit = 0; bit < 8; bit++) {
                    uint64_t val = 30ULL * b + WHEEL_R[bit];
                    if (val % (uint64_t)p == 0) {
                        m |= (uint8_t)(1u << bit);
                    }
                }
                tbl[b] |= m;
            }
        }
        // Wrap padding for fast 4-byte reads at tail
        for (uint32_t k = 0; k < 4; k++) tbl[P + k] = tbl[k];
        pd.flat.insert(pd.flat.end(), tbl.begin(), tbl.end());
        for (uint32_t b = 0; b < P; b++) {
            uint32_t w = (uint32_t)tbl[b]
                       | ((uint32_t)tbl[b + 1] << 8)
                       | ((uint32_t)tbl[b + 2] << 16)
                       | ((uint32_t)tbl[b + 3] << 24);
            pd.flat32.push_back(w);
        }
        off += P + 4;
        off32 += P;
    }
    return pd;
}

// ============================================================================
// Exact small/large prime metadata with 64-bit Barrett multiplier
// For p >= 71 and L <= 2^60 (~1.15e18), inv = floor(2^64 / p):
//   q = umul64hi(L, inv); rem = L - q * p; if (rem >= p) { rem -= p; q++; }
// is 100% exact!
// ============================================================================
struct SmallPrimeInfo {
    uint32_t p;
    uint32_t pq;     // p / 30
    uint64_t inv;    // floor(2^64 / p)
    uint8_t  p_cls;  // MOD30_TO_BIT[p % 30]
    uint8_t  pad[7];
};

inline uint64_t barrett_inv64(uint32_t p) {
    return (uint64_t)((((unsigned __int128)1) << 64) / (unsigned __int128)p);
}

// Compute exact initial (byte_off, w_idx) for first composite multiple >= max(p^2, L)
// with gcd(q, 30) == 1, where L is a multiple of 30 (L = 30 * L_byte).
// Returns (abs_byte_off << 3) | w_idx.
__host__ __device__ inline uint64_t init_prime_wheel_state(uint32_t p, uint64_t L_int) {
    uint64_t p64 = (uint64_t)p;
    uint64_t q = (L_int + p64 - 1ULL) / p64;
    if (q < p64) q = p64;
    uint64_t qq = q / 30ULL;
    uint32_t qr = (uint32_t)(q - qq * 30ULL);
    // Find smallest WHEEL_R[w] >= qr
    int w = 0;
    while (w < 8 && WHEEL_R[w] < qr) w++;
    if (w == 8) {
        qq++;
        w = 0;
    }
    uint64_t q_adj = qq * 30ULL + (uint64_t)WHEEL_R[w];
    uint64_t m = p64 * q_adj;
    uint64_t abs_byte = m / 30ULL;
    return (abs_byte << 3) | (uint64_t)w;
}

// Fast Barrett version for device small primes (L_int <= 2^60, p >= 71)
__device__ __forceinline__ uint64_t init_prime_wheel_state_barrett(
    uint32_t p, uint64_t inv_p, uint64_t L_int)
{
    uint64_t p64 = (uint64_t)p;
    // Exact ceil(L_int / p) via floor((L_int + p - 1) / p)
    uint64_t num = L_int + p64 - 1ULL;
    uint64_t q = __umul64hi(num, inv_p);
    uint64_t rem = num - q * p64;
    if (rem >= p64) { q++; }
    if (q < p64) q = p64;

    // q / 30 via magic multiplier: 0x8888888888888889ULL >> 4 is exact for q < 2^60
    // Specifically for divisor 30: mulhi(q, 0x8888888888888889ULL) >> 4
    uint64_t qq = __umul64hi(q, 0x8888888888888889ULL) >> 4;
    uint32_t qr = (uint32_t)(q - qq * 30ULL);
    // Find smallest w with WHEEL_R[w] >= qr (branchless-friendly short loop)
    int w = 0;
    if (qr > 1)  w = 1;
    if (qr > 7)  w = 2;
    if (qr > 11) w = 3;
    if (qr > 13) w = 4;
    if (qr > 17) w = 5;
    if (qr > 19) w = 6;
    if (qr > 23) w = 7;
    if (qr > 29) { qq++; w = 0; }
    uint64_t q_adj = qq * 30ULL + (uint64_t)((w == 0) ? 1 : (w == 1) ? 7 : (w == 2) ? 11 :
                     (w == 3) ? 13 : (w == 4) ? 17 : (w == 5) ? 19 : (w == 6) ? 23 : 29);
    uint64_t m = p64 * q_adj;
    uint64_t abs_byte = __umul64hi(m, 0x8888888888888889ULL) >> 4;
    return (abs_byte << 3) | (uint64_t)w;
}

// ============================================================================
// Fast Base Prime Generation up to LIMIT (up to 10^9 = 50,847,534 primes)
// Uses segmented odd sieve on CPU (~1-2 seconds for 10^9!).
// ============================================================================
inline std::vector<uint32_t> generate_base_primes(uint32_t limit) {
    std::vector<uint32_t> primes;
    if (limit < 2) return primes;
    primes.reserve((size_t)((double)limit / (log((double)limit + 2.0) - 1.1)) + 1024);
    primes.push_back(2);
    if (limit < 3) return primes;

    uint32_t root = (uint32_t)sqrt((double)limit) + 1;
    std::vector<uint8_t> small_comp(root + 1, 0);
    std::vector<uint32_t> small_primes;
    for (uint32_t i = 3; i <= root; i += 2) {
        if (!small_comp[i]) {
            small_primes.push_back(i);
            for (uint64_t j = (uint64_t)i * i; j <= root; j += 2ULL * i) {
                small_comp[(size_t)j] = 1;
            }
        }
    }

    // Cache-friendly segmented odd sieve in 256 KB bit-chunks (= 4,194,304 integers)
    const uint32_t CHUNK_BYTES = 262144u;
    const uint32_t CHUNK_ODDS = CHUNK_BYTES * 8u;
    const uint64_t CHUNK_SPAN = (uint64_t)CHUNK_ODDS * 2ULL;
    std::vector<uint8_t> bits(CHUNK_BYTES);

    for (uint64_t low = 3; low <= limit; low += CHUNK_SPAN) {
        uint64_t high = low + CHUNK_SPAN - 1;
        if (high > limit) high = limit;
        uint32_t n_odds = (uint32_t)((high - low) / 2ULL + 1ULL);
        uint32_t used_bytes = (n_odds + 7u) >> 3;
        memset(bits.data(), 0, used_bytes);

        for (uint32_t p : small_primes) {
            uint64_t start = (uint64_t)p * p;
            if (start > high) break;
            if (start < low) {
                uint64_t rem = low % p;
                start = (rem == 0) ? low : (low + p - rem);
                if ((start & 1ULL) == 0) start += p;
            }
            uint32_t idx = (uint32_t)((start - low) >> 1);
            for (; idx < n_odds; idx += p) {
                bits[idx >> 3] |= (uint8_t)(1u << (idx & 7u));
            }
        }
        for (uint32_t idx = 0; idx < n_odds; idx++) {
            if (((bits[idx >> 3] >> (idx & 7u)) & 1u) == 0) {
                primes.push_back((uint32_t)(low + 2ULL * idx));
            }
        }
    }
    return primes;
}

// ============================================================================
// SplitMix64 hash mixer for replayable ordered gap digests
// ============================================================================
__host__ __device__ inline uint64_t splitmix64(uint64_t x) {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}
