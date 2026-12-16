# Verification of Gilbreath's Conjecture up to $10^{17}$: Algorithm, Formal Proof, and Results

## 1. Mathematical Reduction

Let $p_1 = 2, p_2 = 3, p_3 = 5, \dots$ denote the sequence of prime numbers, and define iterated absolute differences recursively by

$$
d_0(n) = p_n, \qquad d_{j+1}(n) = \lvert d_j(n) - d_j(n+1) \rvert \qquad (j \ge 0,\quad n \ge 1).
$$

**Gilbreath's Conjecture** states that $d_j(1) = 1$ for every $j \ge 1$.

For all odd primes ($n \ge 2$), $d_1(n) = p_{n+1} - p_n$ is positive and even. Introducing the **half-gap sequence**

$$
h_1(n) = \frac{p_{n+2} - p_{n+1}}{2}, \qquad h_{k+1}(n) = \lvert h_k(n) - h_k(n+1) \rvert \qquad (k \ge 1,\quad n \ge 1),
$$

every entry of the odd-tail subtriangle satisfies $d_k(n + 1) = 2 h_k(n)$. Because $d_1(1) = 1$ and $d_{j+1}(1) = \lvert d_j(1) - 2 h_j(1) \rvert$, induction gives the standard **Odlyzko binary-settlement criterion**:

> Fix a window parameter $W$ (here $W = 4096$). Suppose:
> 1. **Exact prefix condition:** $d_j(1) = 1$ for all $1 \le j \le W$.
> 2. **Global binary settlement:** Every contiguous sub-window of primes below $X$ settles to $\lbrace 0, 1 \rbrace$ in the half-gap triangle within $K \le W$ rows (specifically, for every index $n$ with $p_{n+W+1} \le X$, there exists $k \le W$ such that $h_k(n) \in \lbrace 0, 1 \rbrace$, and once an entire interval of row $k$ lies in $\lbrace 0, 1 \rbrace$, all subsequent cells inside its causal cone remain in $\lbrace 0, 1 \rbrace$).
>
> Then $d_j(1) = 1$ for every $1 \le j < \pi(X)$.

The global settlement depth is recorded by Odlyzko's quantity $G(N) = \max_{1 \le n \le N - W} (\text{last } k \text{ with } h_k(n) > 1) + 1$, bounded above by the observed window settlement depth $K$.

---

## 2. Two-Phase GPU Verification Engine

The verification engine (`src/main.cu`, `src/gpu_sieve.cuh`, `src/gpu_phase2.cuh`, `src/common.h`, `src/cpu_ref.h`) partitions $[1{,}966{,}080, 10^{17})$ into **6,209,576** contiguous **super-segments**, each using `N_SEG = 8192` wheel segments of `SEG_BYTES = 65536` bytes ($65536 \times 30 = 1{,}966{,}080$ integers per segment): **8,191 core segments** ($16{,}104{,}161{,}280$ core integers per full super-segment) plus a **1-segment trailing halo** ($1{,}966{,}080$ integers; $16{,}106{,}127{,}360$ integers total) that overlaps the first segment of the immediately following super-segment, guaranteeing seamless causal overlap across boundaries (`minimum_halo_primes = 49,493 >> W = 4096`).

The initial interval $[2, 3{,}932{,}160)$ is verified independently on the host CPU via exact `int64_t` arithmetic (`cpu_verify_first_column` through $W = 4096$ and `cpu_gilbreath_dense`), overlapping the first segment of `super_id = 0` (`first_p = 1,966,123`, `first_seg_last_p = 3,932,153`, `first_seg_cnt = 132,132`).

### 2.1 Phase 1: Mod-30 Wheel Segmented GPU Sieve (`src/gpu_sieve.cuh`)

1. **Base Prime Generation:** The host generates all primes up to $\sqrt{10^{18}} + 4096 = 10^9 + 4096$ ($\pi(10^9) = 50{,}847{,}534$ base primes) in ~1.5 s using a cache-blocked segmented odd sieve, and uploads prime arrays and 32-bit Barrett reciprocals to GPU HBM.
2. **Mod-30 Wheel Encoding:** Each byte represents 30 consecutive integers via the 8 coprime residues $\lbrace 1, 7, 11, 13, 17, 19, 23, 29 \rbrace \pmod{30}$ (bit `0` = prime candidate, bit `1` = composite). Every segment fits in 65,536 bytes of shared memory, stored with a **65-word padded stride** to eliminate shared-memory bank conflicts.
3. **Multi-Tier Prime Dispatch:**
   - **Presieve ($p \le 23$):** Pre-packed 32-bit repeating wheel masks stamped once per CTA using a CTA-once 64-bit modulo offset.
   - **Tier 1a ($29 \le p < P_{\text{priv}} = 256$):** Cooperative shared-memory crossing using 32-bit Barrett period jumps.
   - **Tier 1b ($256 \le p < P_{\text{cut}} = 98{,}304$):** 8-phase wheel-unrolled shared-memory sieve directly inside each segment CTA.
   - **Tier 2 ($98{,}304 \le p < P_{\text{med}} = 500{,}000$):** Strided `medium_direct_scatter_kernel` writing byte/bit cross-off entries directly into segment buckets.
   - **Tier 3 ($500{,}000 \le p \le \sqrt{H}$):** Split into dynamic 256-batch work-stealing `coarse_scatter_mid_kernel` and lockstep coalesced `LDG.128` `coarse_scatter_huge_kernel` with cyclic per-thread split buckets and bank-free padded shared-memory write-combining buffers (`+1` stride), followed by fine per-segment scatter and bit-exact 64-bit bucket overflow detection with automatic replay.
4. **Vectorized Gap Extraction & Replayable Digest:** Each segment extracts half-gaps $h_1(i) = (p_{i+1} - p_i)/2$ into `uint16_t` (flagging any gap exceeding $4096$ or odd gap as overflow), compacts across segment seams (`compact_gaps_kernel` with vectorized `uint4`/`uint2` copies), and computes an **ordered, position-sensitive 64-bit SplitMix64 digest** (`gap_digest`, via `gap_digest_kernel`):

   $$
   \mathrm{digest} = \sum_{i=0}^{N_{\text{core}}-1} \mathrm{SplitMix64}\bigl((i \ll 16) \oplus h_1(i)\bigr) \pmod{2^{64}}.
   $$

### 2.2 Phase 2: Exact Two-Pass Binary-Settlement Verifier (`src/gpu_phase2.cuh`)

Phase 2 verifies binary settlement on contiguous tiles of `1024` core half-gaps padded by trailing overlap halos so every cell's full causal cone lies within the tile:

1. **Pass 2A (Fast Exact IEEE-754 `half2` Screen):**
   - Compiled **strictly without `--use_fast_math`** (`Makefile`), guaranteeing IEEE-754 half-precision (`__half2`) integer subtraction and absolute value are **100% bit-exact** for all integers up to $2048$ (full prime gaps up to $4096$).
   - Seeds the exact $\mathbb{F} _ 2$ parity row before conversion and advances $S_0$ rows ($S_0 = 256$ for $L < 10^{11}$; $S_0 = 384$ for $L \ge 10^{11}$) in register-resident, zero-spill tiles.
   - Any block whose row $S_0 + 1$ contains **only** values in $\lbrace 0, 1 \rbrace$ is immediately certified with $K \le S_0 + 1$. Any block with a cell exceeding $1$ (or an incomplete boundary) is flagged active (~0.3% of blocks at $10^{17}$).
2. **Pass 2B (Exact `uint16_t` Fallback):**
   - Re-evaluates every active block from raw half-gaps in exact `uint16_t` arithmetic up to `max_k_limit = 4096`, computing exact `k_window`, exact `core_max_k`, and checking `unresolved == 0` and `overflow == 0`.
3. **Runtime Guardrails:** Every 100 super-segments (`--spot-every 100`), the host independently re-sieves a random interior sub-window on CPU (`cpu_sieve_interval` + `cpu_gilbreath_dense`) and checks bit-for-bit equality against GPU results. Each completed super-segment is committed atomically to `checkpoint/blocks.tsv` with strict contiguous seam verification.

---

## 3. Formal Verification of Algorithm Soundness in Lean 4 (`lean_proof/`)

To eliminate logical bugs in the reduction, wheel indexing, Barrett arithmetic, two-pass screening, halo-seam gluing, overflow handling, and host checkpoint assembly, the complete verification algorithm is formally verified in **Lean 4.36.0** (`lean_proof/`, zero external Mathlib dependencies):

- **Scale & Trust Level:** **58 Lean modules**, **1,237 public theorems**, checked at **kernel trust level 0 (`-t0`)** with zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `ofReduceBool`, and zero `trustCompiler`. Every theorem depends strictly on Lean's standard logical foundation (`propext`, `Classical.choice`, `Quot.sound`).
- **Top-Level Theorem:** `Gilbreath.gilbreath_algorithm_sound` (`lean_proof/Gilbreath/MainTheorem.lean` & `EndToEnd.lean`) proves that an accepting execution of the modeled multi-GPU host/device program from an empty checkpoint implies `GilbreathBelow X` (every row $1 \le j < \pi(X)$ has $d_j(1) = 1$).
- **Key Verified Subsystems:**
  - `WheelPrimality.lean`, `WheelEnumeration.lean`, `WheelBarrett.lean`, `PresieveExecution.lean`, `GpuSieveExecution.lean`, `SieveBuckets.lean`, `ScatterProjection.lean`, `FineScatterExecution.lean`: exactness of mod-30 wheel crossing, Barrett period jumps, bucket scatter, and gap extraction.
  - `Binary16.lean`, `Binary64Root.lean`, `Phase2Pass2A.lean`, `Phase2Sparse.lean`, `Phase2Execution.lean`, `Phase2Queue.lean`, `Phase2Host.lean`: exactness of IEEE-754 `half2` integer arithmetic up to 2048, $\mathbb{F} _ 2$ parity persistence, Pass 2A screening, and Pass 2B exact fallback.
  - `SeamGluing.lean`, `SuperSegment.lean`, `CheckpointHistory.lean`, `HostCoverage.lean`, `RunHistory.lean`, `CertificateAssembly.lean`: exactness of overlapping halo seams, super-segment stitching, and contiguous checkpoint assembly up to $X$.
- **Explicit Trust Boundary:** The Lean proof verifies the mathematical soundness of the modeled algorithm and its finite-state execution semantics. Correspondence between the C++/CUDA source files and the Lean model was verified by manual line-by-line audit (no verified C++/CUDA compiler or hardware fault model is claimed).

---

## 4. Verification Results up to $10^{17}$

The production sweep ran on **2× NVIDIA H100 NVL (94 GB HBM3)** GPUs (`--nseg 8192 --pcut 98304 --ppriv 256 --pmed 500000 --spot-every 100`), sustaining **0.659 T integers/sec aggregate** across all 6,209,576 super-segments in **42.279 hours** (152,202.72 s) with zero overflows, zero unresolved blocks, and zero CPU spot-check discrepancies.

### Certified Milestones (`data/milestones.log`)

| Cutoff $X$ | Reference | Exact $\pi(X)$ (OEIS A006880) | Global $G$ | Global $K$ | Max Prime Gap | Elapsed (h) |
|---:|---|---:|---:|---:|---:|---:|
| $10^{10}$ | Odlyzko (1993) | `455,052,511` | `333` | `333` | `382` | 0.0002 |
| $10^{11}$ | Odlyzko (1993) | `4,118,054,813` | `417` | `417` | `464` | 0.0003 |
| $10^{12}$ | Odlyzko (1993) | `37,607,912,018` | `481` | `481` | `540` | 0.0005 |
| $10^{13}$ | Odlyzko (1993) | `346,065,536,839` | `635` | `635` | `674` | 0.0035 |
| $10^{14}$ | Plouffe (2025) | `3,204,941,750,802` | `693` | `693` | `804` | 0.0345 |
| $10^{15}$ | Colonna (2026) | `29,844,570,422,669` | `800` | `800` | `906` | 0.3615 |
| $10^{16}$ | New milestone | `279,238,341,033,925` | `969` | `969` | `1132` | 3.8849 |
| **$10^{17}$** | **Target certified** | **`2,623,557,157,654,233`** | **`1199`** | **`1199`** | **`1220`** | **42.2785** |

*Note: Intermediate milestones ($10^{10}$–$10^{16}$) are logged at the first super-segment boundary `frontier_H >= X` (see `data/milestones.log` for exact `frontier_H` and `cum_pi_H`); the final target milestone lands on the exact endpoint `frontier_H` = $10^{17}$ with `cum_pi_H = 2,623,557,157,654,233` matching $\pi(10^{17})$ exactly.*

### Offline Structural Audit of `blocks.tsv` (`data/trace_snapshot.json`)
Running `lean_proof/check_trace.py` on the completed 1,328,428,876-byte checkpoint file (`SHA-256: bd27332698495ade4bf3b9d34505252fab358c5c2a591406c0c2800262526d6b`) confirmed:
- **6,209,576 / 6,209,576** contiguous matching super-segment records covering $[1{,}966{,}080, 10^{17})$ with **0 structural or seam errors**.
- **Exact endpoint count:** `cumulative_reported_primes = 2,623,557,157,654,233` (`source_endpoint_count_matches = true`, `complete_to_target = true`).
- **Minimum halo primes:** `49,493` (at `super_id = 6,000,755`), exceeding the $W = 4096$ causal overlap requirement by more than $12\times$.
- **Independent CPU prefix verification:** Confirmed `core_primes = 146,605`, `halo_primes = 132,132`, `first_column_through = 4096`, `k_window = 127`, `core_max_k = 113`.

---

## 5. Independent Audit & Replication

Because `blocks.tsv` records exact boundary primes, prime counts, `max_gap`, `k_window`, `core_max_k`, and the ordered 64-bit SplitMix64 `gap_digest` for every one of the 6,209,576 super-segments:
1. **Offline Structural Audit (~1 minute on CPU):** `lean_proof/check_trace.py` validates every seam, count, overflow flag, and the independent CPU prefix.
2. **Independent GPU-Free CPU Spot-Checks (`src/spot_check.cpp`):** Any reviewer without a GPU can select arbitrary `super_id`s (or `--random N` / `--record`), independently sieve `[core_L, halo_H)` with a standalone C++17 segmented odd sieve, recompute the exact ordered `gap_digest` and integer Gilbreath settlement depth, and confirm a bit-for-bit match against `blocks.tsv`.
3. **Full Reproduction:** Compiling `src/main.cu` via `make` reproduces the exact $10^{13}$ Odlyzko verification in ~25 s on a single H100 (`./run_verify_and_bench.sh`) and the full $10^{17}$ sweep via `./run_sweep_1e17.sh` (monotonic and resumable upward).
