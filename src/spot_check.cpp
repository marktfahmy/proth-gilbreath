// Independent, GPU-free CPU spot-checker for blocks.tsv super-segments.
// Compiles cleanly with standard C++17 (no CUDA, no external libraries):
//   make spot_check
// Usage:
//   ./spot_check [--checkpoint checkpoint/blocks.tsv] [--ids 0,6209575] [--random N] [--record]

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <random>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

static constexpr uint64_t SEG_SPAN = 1966080ULL; // 65536 mod-30 bytes * 30 integers/byte
static constexpr uint32_t MAX_K_LIMIT = 4096u;

static inline uint64_t splitmix64_cpu(uint64_t x) {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

struct BlockRow {
    uint64_t super_id = 0;
    uint64_t core_L = 0;
    uint64_t core_H = 0;
    uint64_t halo_H = 0;
    uint64_t core_primes = 0;
    uint64_t halo_primes = 0;
    uint64_t first_p = 0;
    uint64_t first_seg_last_p = 0;
    uint64_t first_seg_cnt = 0;
    uint64_t core_last_p = 0;
    uint64_t halo_first_p = 0;
    uint64_t halo_last_p = 0;
    uint32_t max_gap = 0;
    uint32_t k_window = 0;
    uint32_t core_max_k = 0;
    uint64_t gap_digest = 0;
    uint32_t unresolved = 0;
    uint32_t overflow = 0;
};

static bool parse_row(const std::string &line, BlockRow &r) {
    if (line.empty() || line[0] == '#') return false;
    std::istringstream iss(line);
    std::string digest_hex;
    int gpu_id = 0;
    double wall_ms = 0.0;
    if (!(iss >> r.super_id >> r.core_L >> r.core_H >> r.halo_H
              >> r.core_primes >> r.halo_primes
              >> r.first_p >> r.first_seg_last_p >> r.first_seg_cnt
              >> r.core_last_p >> r.halo_first_p >> r.halo_last_p
              >> r.max_gap >> r.k_window >> r.core_max_k
              >> digest_hex >> r.unresolved >> r.overflow
              >> gpu_id >> wall_ms)) {
        return false;
    }
    r.gap_digest = std::stoull(digest_hex, nullptr, 16);
    return true;
}

static std::vector<uint32_t> generate_base_primes_cpu(uint32_t limit) {
    std::vector<uint32_t> primes;
    if (limit < 2) return primes;
    primes.reserve((size_t)((double)limit / (std::log((double)limit + 2.0) - 1.1)) + 1024);
    primes.push_back(2);
    if (limit < 3) return primes;

    uint32_t root = (uint32_t)std::sqrt((double)limit) + 1u;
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

    const uint32_t CHUNK_BYTES = 262144u;
    const uint32_t CHUNK_ODDS = CHUNK_BYTES * 8u;
    const uint64_t CHUNK_SPAN = (uint64_t)CHUNK_ODDS * 2ULL;
    std::vector<uint8_t> bits(CHUNK_BYTES);

    for (uint64_t low = 3; low <= limit; low += CHUNK_SPAN) {
        uint64_t high = std::min<uint64_t>(low + CHUNK_SPAN - 1ULL, limit);
        uint32_t n_odds = (uint32_t)((high - low) / 2ULL + 1ULL);
        uint32_t used_bytes = (n_odds + 7u) >> 3;
        std::memset(bits.data(), 0, used_bytes);

        for (uint32_t p : small_primes) {
            uint64_t start = (uint64_t)p * p;
            if (start > high) break;
            if (start < low) {
                uint64_t rem = low % p;
                start = (rem == 0) ? low : (low + p - rem);
                if ((start & 1ULL) == 0) start += p;
            }
            for (uint32_t idx = (uint32_t)((start - low) >> 1); idx < n_odds; idx += p) {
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

// Exact two-pass uint16_t Gilbreath binary-settlement verifier on a slice of a gap buffer.
//   - Fast auto-vectorized int16_t bitwise-OR screen up to screen_halo (256 or 384)
//   - Exact per-column last_gt1 fallback when a tile could raise max_core_k or exceeds screen_halo
struct SliceVerifier {
    static constexpr size_t TILE_OUT = 1024;
    size_t screen_halo = 384;
    std::vector<int16_t> cur16;
    std::vector<uint16_t> cur_u16;
    std::vector<uint16_t> last_gt1;
    uint32_t max_core_k = 1;
    bool ok = true;

    explicit SliceVerifier(size_t shalo) : screen_halo(shalo) {}

    // Returns settled row_k (>= 1) iff entire remaining triangle base [0, valid_len) is in {0, 1}, else 0.
    uint32_t run_fast(const uint16_t *src, size_t avail, size_t core_cnt, size_t max_steps) {
        size_t n = std::min(avail, core_cnt + max_steps);
        cur16.resize(n);
        int16_t * __restrict__ p = cur16.data();

        uint16_t or_all = 0;
        for (size_t i = 0; i < n; i++) {
            uint16_t v = src[i];
            if (v > 32767u) return 0u; // fall back to unsigned exact path
            p[i] = (int16_t)v;
            or_all |= v;
        }
        if (or_all <= 1u) return 1u;

        for (uint32_t s = 0; s < (uint32_t)max_steps; s++) {
            size_t n_diff = n - s - 1;
            if (n_diff < core_cnt) return 0u;
            uint16_t row_or = 0;
            for (size_t i = 0; i < n_diff; i++) {
                int16_t diff = (int16_t)(p[i] - p[i + 1]);
                int16_t mask = (int16_t)(diff >> 15);
                int16_t d = (int16_t)((diff ^ mask) - mask);
                p[i] = d;
                row_or |= (uint16_t)d;
            }
            if (row_or <= 1u) return s + 2u;
        }
        return 0u;
    }

    bool run_exact(const uint16_t *src, size_t avail, size_t core_cnt, size_t max_steps) {
        size_t n = std::min(avail, core_cnt + max_steps);
        cur_u16.assign(src, src + n);
        last_gt1.assign(core_cnt, 0u);

        uint16_t * __restrict__ p = cur_u16.data();
        uint16_t * __restrict__ lg = last_gt1.data();
        for (uint32_t s = 0; s <= (uint32_t)max_steps; s++) {
            uint32_t row_k = s + 1u;
            size_t valid_len = n - s;
            if (valid_len < core_cnt) return false;
            uint16_t or_all = 0;
            for (size_t i = 0; i < core_cnt; i++) {
                uint16_t v = p[i];
                or_all |= v;
                if (v > 1u) lg[i] = (uint16_t)row_k;
            }
            for (size_t i = core_cnt; i < valid_len; i++) {
                or_all |= p[i];
            }
            if (or_all <= 1u) {
                for (size_t i = 0; i < core_cnt; i++) {
                    uint32_t gk = (uint32_t)lg[i] + 1u;
                    if (gk > max_core_k) max_core_k = gk;
                }
                return true;
            }
            if (s == (uint32_t)max_steps || valid_len <= 1) return false;
            size_t n_diff = valid_len - 1;
            for (size_t i = 0; i < n_diff; i++) {
                uint16_t a = p[i], b = p[i + 1];
                p[i] = (a > b) ? (uint16_t)(a - b) : (uint16_t)(b - a);
            }
        }
        return false;
    }

    void verify_range(const uint16_t *base, size_t total_len, size_t start, size_t end) {
        for (size_t pos = start; pos < end && ok; pos += TILE_OUT) {
            size_t step = std::min(TILE_OUT, end - pos);
            size_t avail = total_len - pos;
            uint32_t rk = run_fast(base + pos, avail, step, screen_halo);
            if (rk != 0u) {
                if (rk > max_core_k) {
                    if (!run_exact(base + pos, avail, step, rk - 1u)) ok = false;
                }
            } else {
                if (!run_exact(base + pos, avail, step, MAX_K_LIMIT)) ok = false;
            }
        }
    }
};

struct BatchVerifier {
    static constexpr size_t BATCH_CORE = 16u * 1024u * 1024u; // 32 MB rolling buffer
    size_t screen_halo = 384;
    unsigned num_threads = 1;
    uint64_t core_target = 0;
    uint64_t core_done = 0;
    uint64_t pushed = 0;
    std::vector<uint16_t> buf;
    uint32_t max_core_k = 1;
    bool ok = true;

    BatchVerifier(uint64_t target, size_t shalo, unsigned threads)
        : screen_halo(shalo), num_threads(std::max(1u, threads)), core_target(target) {
        buf.reserve(BATCH_CORE + MAX_K_LIMIT + 1024);
    }

    void process_batch(size_t n_core) {
        if (n_core == 0 || !ok) return;
        unsigned nt = num_threads;
        if (n_core < SliceVerifier::TILE_OUT * 4u) nt = 1u;
        if (nt == 1u) {
            SliceVerifier sv(screen_halo);
            sv.max_core_k = max_core_k;
            sv.verify_range(buf.data(), buf.size(), 0, n_core);
            if (!sv.ok) ok = false;
            if (sv.max_core_k > max_core_k) max_core_k = sv.max_core_k;
        } else {
            std::vector<std::thread> pool;
            std::vector<uint32_t> tk(nt, max_core_k);
            std::vector<uint8_t> tok(nt, 1);
            size_t chunk = (n_core + nt - 1u) / nt;
            chunk = ((chunk + SliceVerifier::TILE_OUT - 1u) / SliceVerifier::TILE_OUT) * SliceVerifier::TILE_OUT;
            for (unsigned t = 0; t < nt; t++) {
                size_t s = std::min(n_core, (size_t)t * chunk);
                size_t e = std::min(n_core, s + chunk);
                if (s >= e) continue;
                pool.emplace_back([&, t, s, e]() {
                    SliceVerifier sv(screen_halo);
                    sv.max_core_k = tk[t];
                    sv.verify_range(buf.data(), buf.size(), s, e);
                    tk[t] = sv.max_core_k;
                    tok[t] = sv.ok ? 1u : 0u;
                });
            }
            for (auto &th : pool) th.join();
            for (unsigned t = 0; t < nt; t++) {
                if (!tok[t]) ok = false;
                if (tk[t] > max_core_k) max_core_k = tk[t];
            }
        }
        size_t rem = buf.size() - n_core;
        if (rem > 0) std::memmove(buf.data(), buf.data() + n_core, rem * sizeof(uint16_t));
        buf.resize(rem);
        core_done += n_core;
    }

    inline void push_gap(uint16_t h1) {
        if (pushed >= core_target + MAX_K_LIMIT) return;
        buf.push_back(h1);
        pushed++;
        if (core_done < core_target && buf.size() >= BATCH_CORE + MAX_K_LIMIT) {
            size_t step = (size_t)std::min<uint64_t>(BATCH_CORE, core_target - core_done);
            process_batch(step);
        }
    }

    void finish() {
        if (core_done < core_target && ok) {
            size_t step = (size_t)std::min<uint64_t>(core_target - core_done, buf.size());
            process_batch(step);
        }
    }
};

static bool verify_block(const BlockRow &exp, const std::vector<uint32_t> &base_primes, unsigned num_threads) {
    auto t0 = std::chrono::steady_clock::now();
    uint64_t L = exp.core_L;
    uint64_t core_H = exp.core_H;
    uint64_t halo_H = exp.halo_H;
    uint64_t first_seg_H = std::min<uint64_t>(L + SEG_SPAN, core_H);

    uint64_t root = (uint64_t)std::floor(std::sqrt((double)(halo_H - 1ULL)));
    while ((root + 1ULL) * (root + 1ULL) <= halo_H - 1ULL) root++;
    while (root * root > halo_H - 1ULL) root--;

    uint64_t core_primes = 0, halo_primes = 0, first_seg_cnt = 0;
    uint64_t first_p = 0, first_seg_last_p = 0, core_last_p = 0;
    uint64_t halo_first_p = 0, halo_last_p = 0;
    uint32_t max_gap = 0;
    uint64_t digest = 0;
    uint64_t gap_idx = 0;
    uint64_t core_gap_target = (exp.halo_primes > 0) ? exp.core_primes
                                                     : (exp.core_primes > 0 ? exp.core_primes - 1ULL : 0ULL);
    uint64_t eff_core_verify = (exp.halo_primes > 0)
                                   ? core_gap_target
                                   : ((core_gap_target > MAX_K_LIMIT) ? (core_gap_target - MAX_K_LIMIT) : 0ULL);

    uint32_t eff_s0 = (L < 100000000000ULL) ? 256u : 384u;
    BatchVerifier verifier(eff_core_verify, eff_s0, num_threads);
    uint64_t prev_p = 0;

    auto emit_prime = [&](uint64_t p) {
        if (p < core_H) {
            core_primes++;
            if (first_p == 0) first_p = p;
            core_last_p = p;
            if (p < first_seg_H) {
                first_seg_cnt++;
                first_seg_last_p = p;
            }
        } else {
            halo_primes++;
            if (halo_first_p == 0) halo_first_p = p;
            halo_last_p = p;
        }
        if (prev_p != 0) {
            uint64_t g = p - prev_p;
            if (g > max_gap) max_gap = (uint32_t)g;
            uint16_t h1 = (uint16_t)(g >> 1);
            if (gap_idx < core_gap_target) {
                digest += splitmix64_cpu((gap_idx << 16) ^ (uint64_t)h1);
            }
            verifier.push_gap(h1);
            gap_idx++;
        }
        prev_p = p;
    };

    // Fast 2-level segmented odd sieve across [L, halo_H):
    // - Small primes (p <= SMALL_LIM) sieved per 256 KB L2-friendly sub-chunk
    // - Large primes (SMALL_LIM < p <= root) tracked by persistent odd-index cursor across 16 MB super-chunks (zero % in inner loop)
    const uint32_t SMALL_LIM = 65536u;
    const uint32_t SUB_BYTES = 262144u;                  // 256 KB = 2,097,152 odds
    const uint32_t SUB_ODDS = SUB_BYTES * 8u;
    const uint32_t SUBS_PER_SUPER = 64u;                 // 64 * 256 KB = 16 MB super-chunk = 268.4M ints
    const uint64_t SUPER_ODDS = (uint64_t)SUB_ODDS * SUBS_PER_SUPER;
    const uint64_t SUPER_SPAN = SUPER_ODDS * 2ULL;

    uint64_t lo = (L < 3ULL) ? 3ULL : L;
    if ((lo & 1ULL) == 0ULL) lo++;
    if (L <= 2ULL && 2ULL < halo_H) emit_prime(2ULL);

    uint64_t hi_odd = ((halo_H - 1ULL) & 1ULL) ? (halo_H - 1ULL) : (halo_H - 2ULL);
    if (lo <= hi_odd) {
        uint64_t total_odds = ((hi_odd - lo) >> 1) + 1ULL;

        size_t split_idx = 1;
        while (split_idx < base_primes.size() && base_primes[split_idx] <= SMALL_LIM && base_primes[split_idx] <= root) {
            split_idx++;
        }
        size_t end_idx = split_idx;
        while (end_idx < base_primes.size() && base_primes[end_idx] <= root) {
            end_idx++;
        }

        // Precompute initial odd-index offset once per large prime (relative to lo)
        size_t n_large = end_idx - split_idx;
        std::vector<uint64_t> large_next(n_large);
        for (size_t k = 0; k < n_large; k++) {
            uint64_t p = base_primes[split_idx + k];
            uint64_t start = p * p;
            if (start < lo) {
                uint64_t rem = lo % p;
                start = (rem == 0ULL) ? lo : (lo + p - rem);
                if ((start & 1ULL) == 0ULL) start += p;
            }
            large_next[k] = (start <= hi_odd) ? ((start - lo) >> 1) : total_odds;
        }

        std::vector<uint64_t> super_words((size_t)((SUB_BYTES * SUBS_PER_SUPER) >> 3));
        uint8_t *super_bits = reinterpret_cast<uint8_t *>(super_words.data());
        for (uint64_t super_off = 0; super_off < total_odds; super_off += SUPER_ODDS) {
            uint64_t super_n = std::min<uint64_t>(SUPER_ODDS, total_odds - super_off);
            uint64_t super_end = super_off + super_n;
            size_t used_super_bytes = (size_t)((super_n + 7ULL) >> 3);
            std::memset(super_bits, 0, used_super_bytes);

            // 1. Small primes in L2-resident 256 KB sub-chunks
            for (uint64_t sub_rel = 0; sub_rel < super_n; sub_rel += SUB_ODDS) {
                uint32_t sub_n = (uint32_t)std::min<uint64_t>(SUB_ODDS, super_n - sub_rel);
                uint64_t chunk_lo = lo + 2ULL * (super_off + sub_rel);
                uint64_t chunk_hi = chunk_lo + 2ULL * (sub_n - 1ULL);
                uint8_t *sub_ptr = super_bits + (size_t)(sub_rel >> 3);

                for (size_t i = 1; i < split_idx; i++) {
                    uint64_t p = base_primes[i];
                    uint64_t start = p * p;
                    if (start > chunk_hi) break;
                    if (start < chunk_lo) {
                        uint64_t rem = chunk_lo % p;
                        start = (rem == 0ULL) ? chunk_lo : (chunk_lo + p - rem);
                        if ((start & 1ULL) == 0ULL) start += p;
                    }
                    for (uint32_t idx = (uint32_t)((start - chunk_lo) >> 1); idx < sub_n; idx += (uint32_t)p) {
                        sub_ptr[idx >> 3] |= (uint8_t)(1u << (idx & 7u));
                    }
                }
            }

            // 2. Large primes via persistent cursor (zero modulo in loop!)
            for (size_t k = 0; k < n_large; k++) {
                uint64_t cur = large_next[k];
                if (cur >= super_end) continue;
                uint64_t p = base_primes[split_idx + k];
                do {
                    uint64_t rel = cur - super_off;
                    super_bits[(size_t)(rel >> 3)] |= (uint8_t)(1u << (rel & 7u));
                    cur += p;
                } while (cur < super_end);
                large_next[k] = cur;
            }

            // 3. Extract surviving primes in strictly increasing order via 64-bit word scan
            uint64_t full_words = super_n >> 6;
            for (uint64_t w = 0; w < full_words; w++) {
                uint64_t inv = ~super_words[(size_t)w];
                uint64_t base_odd = super_off + (w << 6);
                while (inv) {
                    unsigned bit = (unsigned)__builtin_ctzll(inv);
                    emit_prime(lo + 2ULL * (base_odd + bit));
                    inv &= inv - 1ULL;
                }
            }
            for (uint64_t rel = full_words << 6; rel < super_n; rel++) {
                if (((super_bits[(size_t)(rel >> 3)] >> (rel & 7u)) & 1u) == 0u) {
                    emit_prime(lo + 2ULL * (super_off + rel));
                }
            }
        }
    }

    // Flush any remaining core gaps in verifier buffer
    verifier.finish();

    bool exact = true;
    auto check_eq = [&](const char *name, uint64_t got, uint64_t want) {
        if (got != want) {
            fprintf(stderr, "  [MISMATCH] super_id=%llu %s: cpu=%llu checkpoint=%llu\n",
                    (unsigned long long)exp.super_id, name,
                    (unsigned long long)got, (unsigned long long)want);
            exact = false;
        }
    };
    check_eq("core_primes", core_primes, exp.core_primes);
    check_eq("halo_primes", halo_primes, exp.halo_primes);
    check_eq("first_p", first_p, exp.first_p);
    check_eq("first_seg_last_p", first_seg_last_p, exp.first_seg_last_p);
    check_eq("first_seg_cnt", first_seg_cnt, exp.first_seg_cnt);
    check_eq("core_last_p", core_last_p, exp.core_last_p);
    check_eq("halo_first_p", halo_first_p, exp.halo_first_p);
    check_eq("halo_last_p", halo_last_p, exp.halo_last_p);
    check_eq("max_gap", max_gap, exp.max_gap);
    if (digest != exp.gap_digest) {
        fprintf(stderr, "  [MISMATCH] super_id=%llu gap_digest: cpu=%016llx checkpoint=%016llx\n",
                (unsigned long long)exp.super_id,
                (unsigned long long)digest, (unsigned long long)exp.gap_digest);
        exact = false;
    }
    if (!verifier.ok || verifier.max_core_k > MAX_K_LIMIT) {
        fprintf(stderr, "  [MISMATCH] super_id=%llu CPU settlement failed (cpu_k=%u)\n",
                (unsigned long long)exp.super_id, verifier.max_core_k);
        exact = false;
    }
    // Pass 2A screens at S0=256 (L < 10^11) or S0=384 (L >= 10^11), so checkpoint core_max_k
    // is either exact (when > eff_s0 + 1) or bounded above by eff_s0 + 1 >= cpu_k.
    if (verifier.max_core_k > eff_s0 + 1u && verifier.max_core_k != exp.core_max_k) {
        fprintf(stderr, "  [MISMATCH] super_id=%llu core_max_k: cpu=%u checkpoint=%u\n",
                (unsigned long long)exp.super_id, verifier.max_core_k, exp.core_max_k);
        exact = false;
    }
    if (verifier.max_core_k > exp.core_max_k) {
        fprintf(stderr, "  [MISMATCH] super_id=%llu cpu_k=%u > checkpoint core_max_k=%u\n",
                (unsigned long long)exp.super_id, verifier.max_core_k, exp.core_max_k);
        exact = false;
    }

    double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    if (exact) {
        printf("[PASS] super_id=%llu [%llu, %llu) | primes=%llu+%llu | max_gap=%u | cpu_k=%u (ckpt=%u) | digest=%016llx (EXACT, %.1fs)\n",
               (unsigned long long)exp.super_id,
               (unsigned long long)exp.core_L, (unsigned long long)exp.core_H,
               (unsigned long long)core_primes, (unsigned long long)halo_primes,
               max_gap, verifier.max_core_k, exp.core_max_k, (unsigned long long)digest, secs);
        fflush(stdout);
    }
    return exact;
}

int main(int argc, char **argv) {
    std::string ckpt_path = "checkpoint/blocks.tsv";
    std::vector<uint64_t> target_ids;
    size_t random_count = 0;
    uint64_t seed = 42;
    bool include_records = false;
    unsigned num_threads = std::min(8u, std::max(1u, std::thread::hardware_concurrency()));

    for (int i = 1; i < argc; i++) {
        std::string a = argv[i];
        if (a == "--checkpoint" && i + 1 < argc) ckpt_path = argv[++i];
        else if (a == "--ids" && i + 1 < argc) {
            std::stringstream ss(argv[++i]);
            std::string item;
            while (std::getline(ss, item, ',')) {
                if (!item.empty()) target_ids.push_back(std::stoull(item));
            }
        } else if (a == "--random" && i + 1 < argc) random_count = std::stoull(argv[++i]);
        else if (a == "--seed" && i + 1 < argc) seed = std::stoull(argv[++i]);
        else if (a == "--threads" && i + 1 < argc) num_threads = (unsigned)std::max(1UL, std::stoul(argv[++i]));
        else if (a == "--record") include_records = true;
        else {
            fprintf(stderr, "Usage: %s [--checkpoint path] [--ids id1,id2,...] [--random N] [--seed S] [--threads T] [--record]\n", argv[0]);
            return 1;
        }
    }
    if (target_ids.empty() && random_count == 0 && !include_records) {
        target_ids = {0ULL, 6209575ULL};
    }

    std::ifstream in(ckpt_path);
    if (!in) {
        fprintf(stderr, "Error: cannot open checkpoint file '%s'\n", ckpt_path.c_str());
        return 1;
    }

    std::vector<BlockRow> selected;
    BlockRow max_k_row{}, max_gap_row{};
    bool have_max = false;
    std::mt19937_64 rng(seed);
    std::vector<BlockRow> reservoir;
    size_t total_rows = 0;

    std::sort(target_ids.begin(), target_ids.end());
    target_ids.erase(std::unique(target_ids.begin(), target_ids.end()), target_ids.end());

    std::string line;
    while (std::getline(in, line)) {
        BlockRow row;
        if (!parse_row(line, row)) continue;
        total_rows++;
        if (std::binary_search(target_ids.begin(), target_ids.end(), row.super_id)) {
            selected.push_back(row);
        }
        if (include_records) {
            if (!have_max || row.core_max_k > max_k_row.core_max_k) max_k_row = row;
            if (!have_max || row.max_gap > max_gap_row.max_gap) max_gap_row = row;
            have_max = true;
        }
        if (random_count > 0) {
            if (reservoir.size() < random_count) {
                reservoir.push_back(row);
            } else {
                size_t j = rng() % total_rows;
                if (j < random_count) reservoir[j] = row;
            }
        }
    }

    auto add_unique = [&](const BlockRow &r) {
        for (const auto &x : selected) if (x.super_id == r.super_id) return;
        selected.push_back(r);
    };
    if (include_records && have_max) {
        add_unique(max_k_row);
        add_unique(max_gap_row);
    }
    for (const auto &r : reservoir) add_unique(r);

    if (selected.empty()) {
        fprintf(stderr, "No matching super_ids found in '%s' (total rows=%zu)\n", ckpt_path.c_str(), total_rows);
        return 1;
    }

    uint64_t max_H = 0;
    for (const auto &r : selected) if (r.halo_H > max_H) max_H = r.halo_H;
    uint32_t max_root = (uint32_t)std::ceil(std::sqrt((double)max_H)) + 16u;
    printf("Generating base primes up to %u for %zu selected block(s) (%u thread(s))...\n",
           max_root, selected.size(), num_threads);
    std::vector<uint32_t> base_primes = generate_base_primes_cpu(max_root);
    printf("Generated %zu base primes.\n", base_primes.size());

    size_t passed = 0;
    for (const auto &r : selected) {
        if (verify_block(r, base_primes, num_threads)) passed++;
    }
    bool all_ok = (passed == selected.size());
    printf("%s (%zu/%zu blocks verified bit-for-bit)\n",
           all_ok ? "ALL SPOT CHECKS PASSED" : "SPOT CHECK FAILED",
           passed, selected.size());
    return all_ok ? 0 : 1;
}
