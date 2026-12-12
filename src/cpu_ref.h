#pragma once
#include "common.h"
#include <vector>
#include <algorithm>
#include <stdint.h>
#include <stdio.h>

// Exact CPU sieve on half-open interval [L, H) using base_primes covering <= floor(sqrt(H - 1)).
// Appends all primes in [L, H) in strictly increasing order to out_primes.
inline void cpu_sieve_interval(
    uint64_t L, uint64_t H,
    const std::vector<uint32_t> &base_primes,
    std::vector<uint64_t> &out_primes)
{
    out_primes.clear();
    if (H <= 2 || L >= H) return;
    if (L <= 2 && 2 < H) out_primes.push_back(2);

    uint64_t lo = (L < 3ULL) ? 3ULL : L;
    if ((lo & 1ULL) == 0) lo++;
    if (lo >= H) return;

    uint64_t hi_odd = ((H - 1ULL) & 1ULL) ? (H - 1ULL) : (H - 2ULL);
    if (lo > hi_odd) return;

    uint64_t root = (uint64_t)floor(sqrt((double)(H - 1ULL)));
    while ((root + 1ULL) * (root + 1ULL) <= H - 1ULL) root++;
    while (root * root > H - 1ULL) root--;

    if (base_primes.empty() || base_primes.back() < root) {
        fprintf(stderr, "FATAL: cpu_sieve_interval base_primes max=%u < sqrt(H-1)=%llu\n",
                base_primes.empty() ? 0u : base_primes.back(), (unsigned long long)root);
        exit(1);
    }

    uint64_t n_odds = ((hi_odd - lo) >> 1) + 1ULL;
    std::vector<uint8_t> comp((size_t)((n_odds + 7ULL) >> 3), 0);

    for (size_t i = 1; i < base_primes.size(); i++) {
        uint64_t p = base_primes[i];
        if (p > root) break;
        uint64_t start = p * p;
        if (start < lo) {
            uint64_t rem = lo % p;
            start = (rem == 0) ? lo : (lo + p - rem);
            if ((start & 1ULL) == 0) start += p;
        }
        if (start > hi_odd) continue;
        uint64_t idx = (start - lo) >> 1;
        for (; idx < n_odds; idx += p) {
            comp[(size_t)(idx >> 3)] |= (uint8_t)(1u << (idx & 7u));
        }
    }

    for (uint64_t idx = 0; idx < n_odds; idx++) {
        if (((comp[(size_t)(idx >> 3)] >> (idx & 7u)) & 1u) == 0) {
            out_primes.push_back(lo + (idx << 1));
        }
    }
}

struct CpuGilbreathResult {
    uint32_t k_window;       // First row k (>=1, where h_1 is row 1) where ALL valid [0, nh - k] are in {0,1}
    uint32_t core_max_k;     // Exact Odlyzko G over core [0, core_len): max_{i<core_len} (last k with h_k(i)>1) + 1
    uint32_t max_gap;        // Max full prime gap 2*h_1(i)
    bool settled;            // True if settled within max_k_limit
};

// Exact CPU dense uint16_t reference on half-gaps h1[0..nh-1] (row 1 = h1).
// core_len <= nh is the non-overlapping prefix for exact per-index G tracking.
// If dump_step > 0 (e.g. 64), optionally dumps row h_{1+dump_step} into out_row.
inline CpuGilbreathResult cpu_gilbreath_dense(
    const std::vector<uint16_t> &h1,
    size_t core_len,
    uint32_t max_k_limit,
    int dump_step = -1,
    std::vector<uint16_t> *out_row = nullptr)
{
    CpuGilbreathResult res{};
    size_t nh = h1.size();
    if (nh == 0) { res.k_window = 1; res.core_max_k = 1; res.settled = true; return res; }
    if (core_len > nh) core_len = nh;

    std::vector<uint16_t> cur = h1;
    std::vector<uint32_t> last_gt1(core_len, 0);
    for (size_t i = 0; i < nh; i++) {
        if ((uint32_t)h1[i] * 2u > res.max_gap) res.max_gap = (uint32_t)h1[i] * 2u;
    }

    for (uint32_t s = 0; s <= max_k_limit; s++) {
        uint32_t row_k = s + 1; // h_1 is row 1
        size_t valid_len = nh - s;
        if (valid_len == 0) {
            res.settled = false;
            return res;
        }
        if (dump_step == (int)s && out_row) {
            out_row->assign(cur.begin(), cur.begin() + (ptrdiff_t)valid_len);
        }

        bool any_gt1 = false;
        size_t core_lim = (core_len < valid_len) ? core_len : valid_len;
        for (size_t i = 0; i < core_lim; i++) {
            if (cur[i] > 1) {
                any_gt1 = true;
                last_gt1[i] = row_k;
            }
        }
        for (size_t i = core_lim; i < valid_len; i++) {
            if (cur[i] > 1) {
                any_gt1 = true;
                break;
            }
        }

        if (!any_gt1) {
            res.k_window = row_k;
            uint32_t cmk = 1;
            for (size_t i = 0; i < core_len; i++) {
                uint32_t gk = last_gt1[i] + 1;
                if (gk > cmk) cmk = gk;
            }
            res.core_max_k = cmk;
            res.settled = true;
            return res;
        }

        if (s == max_k_limit) break;
        for (size_t i = 0; i + 1 < valid_len; i++) {
            int d = (int)cur[i] - (int)cur[i + 1];
            cur[i] = (uint16_t)(d < 0 ? -d : d);
        }
    }
    res.settled = false;
    return res;
}

// Direct exact integer verification of the first column d_j(1) == 1 for ALL 1 <= j <= K,
// starting from p_1 = 2, p_2 = 3, ..., p_{K+1} (all primes in [2, ...]).
// Also checks that row K is binary on [2, ..., n_primes - K] (or returns actual K_prefix).
inline bool cpu_verify_first_column(
    const std::vector<uint64_t> &initial_primes,
    uint32_t K_check,
    uint32_t *out_failed_j = nullptr)
{
    if (initial_primes.size() < (size_t)K_check + 1) return false;
    if (initial_primes[0] != 2 || initial_primes[1] != 3) return false;

    std::vector<int64_t> row(K_check + 1);
    for (uint32_t i = 0; i <= K_check; i++) row[i] = (int64_t)initial_primes[i];

    for (uint32_t j = 1; j <= K_check; j++) {
        size_t len = (size_t)(K_check + 1 - j);
        for (size_t i = 0; i < len; i++) {
            int64_t d = row[i] - row[i + 1];
            row[i] = (d < 0) ? -d : d;
        }
        if (row[0] != 1) {
            if (out_failed_j) *out_failed_j = j;
            return false;
        }
    }
    return true;
}
