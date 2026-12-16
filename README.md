# Verification of Gilbreath's Conjecture up to $10^{17}$

This repository contains the GPU verification engine, complete Lean 4.36 formal soundness proof of the verification algorithm, Lean 4.36 formal analytical reductions and structural obstructions for the conjecture itself, milestone data, and standalone replication/audit tooling for **Gilbreath's Conjecture** up to **$10^{17}$**:

- **Certified range:** $[2, 10^{17}]$ ($\pi(10^{17}) = 2{,}623{,}557{,}157{,}654{,}233$, exact match to OEIS A006880)
- **Observed bounds:** Global $G = 1199$, global window settlement $K = 1199 \le W = 4096$, maximal prime gap = $1220$
- **Super-segments audited:** `6,209,576` contiguous blocks with `0` overflows, `0` unresolved windows, and `0` seam mismatches
- **Algorithm soundness proof (`lean_proof/`):** **58 Lean 4 modules / 1,237 public theorems** verified at kernel trust level 0 (`-t0`, standard axioms only: `propext`, `Classical.choice`, `Quot.sound`)
- **Analytical reductions & obstructions (`lean_conjecture/`):** **194 Lean 4 files / 1,035 audited theorems** (179 mathematical modules + 12 `-t0` axiom audit drivers + 2 sweep-bridge adapters connecting `Gilbreath.Problem.GilbreathBelow X` to tail/reduction hypotheses + root `Conjecture.lean`) verified at `-t0` with standard axioms only

For full mathematical and engineering details, see [ALGORITHM_REPORT.md](ALGORITHM_REPORT.md) and [PROVEN_RESULTS.md](PROVEN_RESULTS.md) (complete catalog of formal Lean theorems and literature attributions).

---

## Repository Structure

```text
.
├── ALGORITHM_REPORT.md        # Technical report on the GPU algorithm, Lean 4 proof, and 10^17 results
├── PROVEN_RESULTS.md          # Complete index of formal Lean 4 theorems, companion results & attributions
├── Makefile                   # Portable build for gilbreath_gpu (CUDA) and spot_check (CPU-only C++17)
├── run_verify_and_bench.sh    # Runs 10^13 Odlyzko verification + multi-height GPU benchmark
├── run_sweep_1e17.sh          # Runs the full monotonic, resumable GPU sweep to 10^17
├── src/
│   ├── common.h               # Mod-30 wheel geometry, Barrett helpers, CPU base-prime sieve, SplitMix64
│   ├── cpu_ref.h              # Exact CPU segmented sieve and integer Gilbreath difference reference
│   ├── gpu_sieve.cuh          # Phase 1: multi-tier mod-30 GPU segmented sieve & gap compaction
│   ├── gpu_phase2.cuh         # Phase 2: exact half2 Pass 2A screen + exact uint16 Pass 2B fallback
│   ├── main.cu                # Host orchestrator, seam verification, checkpointing, and test suite
│   ├── prof_sieve.cu          # Micro-benchmarking utility for Phase 1 sieve kernels
│   └── spot_check.cpp         # Standalone GPU-free C++17 CPU spot-checker for blocks.tsv
├── scripts/
│   └── verify_checkpoint.sh   # Automated SHA-256 + full seam audit + CPU spot-check on blocks.tsv
├── data/
│   ├── milestones.log         # Certified milestones from 10^10 through 10^17
│   ├── trace_snapshot.json    # Full structural audit JSON for all 6,209,576 completed blocks
│   ├── blocks.tsv.sha256      # SHA-256 checksums for blocks.tsv and blocks.tsv.zst
│   └── verify_and_bench.log   # Recorded 10^13 verification and 2-GPU benchmark output
├── lean_proof/                # Complete Lean 4.36 formal soundness proof of the verification algorithm
│   ├── Gilbreath.lean
│   ├── Gilbreath/*.lean       # 58 kernel-verified Lean 4 modules (1,237 public theorems)
│   ├── verify.sh              # Clean rebuild + trust-level-0 axiom & source-manifest audit
│   ├── check_trace.py         # Full structural & seam verifier for checkpoint/blocks.tsv
│   └── ...
└── lean_conjecture/           # Lean 4.36 analytical reductions, structural theorems & obstructions
    ├── Conjecture.lean        # Root library importing all 179 mathematical modules
    ├── Conjecture/*.lean      # 191 modules (179 mathematical + 12 trust-level-0 axiom audit files)
    ├── integration/           # SweepAdapter.lean & NeonSweepAdapter.lean (bridges to lean_proof)
    ├── verify.sh              # Clean rebuild + trust-level-0 audit across all modules & adapters
    └── check_axioms.py        # Prohibited-keyword scan and -t0 axiom log checker
```

Every script resolves paths dynamically relative to the repository root, so you can clone this repository into **any directory** and run every command below without modifying any file.

---

## 1. Downloading & Auditing the Full $10^{17}$ Checkpoint (`blocks.tsv`)

Because the complete checkpoint trace `blocks.tsv` is **1.3 GB** (`1,328,428,876` bytes, exceeding GitHub's 100 MB file limit), it is hosted externally along with a `zstd`-compressed copy (`354 MB`) and SHA-256 checksum:

- **Uncompressed (`1.3 GB`):** https://marktfahmy.ca/reference/blocks.tsv
- **Compressed (`354 MB`, recommended):** https://marktfahmy.ca/reference/blocks.tsv.zst
- **SHA-256 checksum:** https://marktfahmy.ca/reference/blocks.tsv.sha256

### Download (Compressed — Fastest)

```bash
mkdir -p checkpoint
curl -L https://marktfahmy.ca/reference/blocks.tsv.zst -o checkpoint/blocks.tsv.zst
zstd -d checkpoint/blocks.tsv.zst -o checkpoint/blocks.tsv
```

*(Or download uncompressed directly: `curl -L https://marktfahmy.ca/reference/blocks.tsv -o checkpoint/blocks.tsv`.)*

### Run Full Offline Structural Audit & Independent CPU Spot-Checks (No GPU Required)

```bash
./scripts/verify_checkpoint.sh
```

This performs three independent checks with no GPU required:
1. Verifies the SHA-256 of `checkpoint/blocks.tsv` matches `bd27332698495ade4bf3b9d34505252fab358c5c2a591406c0c2800262526d6b`.
2. Runs `lean_proof/check_trace.py` across all **6,209,576** super-segments to verify gap-free contiguity to $10^{17}$, overlapping halo-seam equality, zero overflows/unresolved blocks, exact cumulative $\pi(10^{17}) = 2{,}623{,}557{,}157{,}654{,}233$, and independent CPU initialization on $[2, 3{,}932{,}160)$.
3. Compiles and runs `spot_check` (`src/spot_check.cpp`), an independent pure-C++17 segmented odd sieve + exact integer Gilbreath verifier, checking exact prime counts, boundary primes, `max_gap`, binary settlement depth, and the exact 64-bit ordered SplitMix64 `gap_digest` on selected blocks.

You can also spot-check arbitrary random blocks or the global record-$G$ / record-gap blocks on CPU:

```bash
make spot_check
./spot_check --checkpoint checkpoint/blocks.tsv --record --random 5 --seed 12345
```

---

## 2. Reproducing the Lean 4 Proofs (`-t0`)

Requires [elan](https://github.com/leanprover/elan) (which automatically installs the toolchain pinned in `lean-toolchain`, `leanprover/lean4:v4.36.0`) and Python 3.

### Algorithm Soundness Proof (`lean_proof/`)

```bash
./lean_proof/verify.sh
```

This executes:
1. `refresh_audit.py` — regenerates `Gilbreath/AxiomsAudit.lean` and `theorem_inventory.json`.
2. Clean `lake --no-cache build` (capped to $\le 4$ CPU cores via `LEAN_NUM_THREADS=4` and `taskset` when available).
3. Trust-level-0 kernel audit (`lake env lean -j1 -M4096 -t0 Gilbreath/AxiomsAudit.lean`).
4. `check_dependencies.py` — verifies all **1,237** theorems depend strictly on `{propext, Classical.choice, Quot.sound}` and that `Gilbreath.gilbreath_algorithm_sound` is checked.
5. `verify_artifacts.py` — verifies clean build logs, zero prohibited keywords (`sorry`, `admit`, `axiom`, `ofReduceBool`, `trustCompiler`), and exact SHA-256 hashes of all production source files in `lean_proof/source_manifest.json`.

### Analytical Reductions & Obstructions (`lean_conjecture/`)

```bash
./lean_conjecture/verify.sh
```

This builds all **179** mathematical modules in `lean_conjecture/Conjecture/` (auto-building `lean_proof`'s `Gilbreath.Problem` if needed for the cross-package integration bridges), checks all 12 axiom audit files and both `integration/` sweep adapters at trust level 0 (`-t0`), and runs `check_axioms.py` to confirm all **1,035** audited declarations use strictly `{propext, Classical.choice, Quot.sound}` with zero prohibited keywords. For a complete theorem-by-theorem index with literature attributions, see [PROVEN_RESULTS.md](PROVEN_RESULTS.md). Highlights include:
- Unconditional prime short-lag density zero (proved from scratch with a self-contained Chebyshev-type prime upper bound and matched by a sharp $\sqrt{N}$ bounded-gap barrier), quantitative finite diagonal/left-boundary zero-abundance bounds, endpoint-exposure and weighted harmonic lag reductions, single-cut diagonal-maximum delay criteria, and exponential straight-source prediction (`PrimeSpacingMass.lean`, `SparseOrigins.lean`, `LagDensity.lean`, `SkewBarrier.lean`, `EastScarcity.lean`, `LeftZeros.lean`, `EastCompression.lean`, `EastCensus.lean`, `HarmonicTest.lean`, `EastPlateau.lean`, `StraightSources.lean`).
- Extremal difference-cone rigidity, multiscale ternary-cone reductions, single-ancestor and sublinear/linear stepdown reductions, and finite-sweep bridge theorems (`Extremal.lean`, `Multiscale.lean`, `SublinearCap.lean`, `LinearStepdown.lean`, `SingleAncestor.lean`, `integration/`).
- Localized sparse deterministic inverse theorem (`PaletteProjection.lean`), sorted endpoint peeling and adjacent-pair box covers (`SortedPeel.lean`, `PeelFromCut.lean`), and 4-row noisy-guard amplitude drift (`GuardDrift.lean`).
- Height-adaptive persistence budgets, jump-weighted local projections, dyadic mismatch transfers, and odd-segment mass bounds (`AdaptivePersistence.lean`, `JumpProjection.lean`, `RankObstructions.lean`, `OddSegmentMass.lean`).
- Fixed disjoint windows across delays, arbitrary-dimension complementary minor propagation ($B^2/32$ odd $h^2$-minors for $J=2$), integer-masked defect tests, exact popcount-layer and translation-invariant carry-sensitive turn bounds, and adaptive sign-block dictionaries (`MinorSplit.lean`, `TurnRows.lean`, `TurnDefects.lean`, `TurnCarry.lean`, `TurnProfile.lean`, `TurnAtlas.lean`, `TurnBalance.lean`).
- Folded residue-coset counting bounds, arbitrary-modulus periodic-sign annihilators, power-of-3 site-period lifts, and coherent multiscale divisor-grid certificates (`PrecursorFold.lean`, `BirthSpacing.lean`, `BirthPeriod.lean`, `DivisorGrid.lean`, `ConeContent.lean`, `GridExposure.lean`).
- Fixed-column interval-maximum strip potentials, exact binary-suffix excess absorption, multi-ray boundary balance ($3/4$ and $k/(k+1)$ unit-root densities), simultaneous shallow prediction bounds, and quadratic Walsh-quantization budgets (`StripPotential.lean`, `StripCensus.lean`, `EastService.lean`, `EastDepth.lean`, `EastEnergy.lean`, `RayTest.lean`, `RayJoint.lean`, `SparseForecast.lean`, `SiblingCensus.lean`, `WalshBudget.lean`).
- Integer-marker square reductions, two-step and arbitrary-window optimal boundary return balances, divisible-run precursor birth, power-of-two gcd descent, and dyadic power-bound automation (`MarkerSquares.lean`, `BoundaryPairs.lean`, `WindowReturn.lean`, `PowerBands.lean`, `RunBirth.lean`, `DyadicMargins.lean`).
- Sliding-window binary trace prescription, dyadic periodic zero-row resets, two-scale rank energy, complementary filter energy, and interior-seed residue locking (`TracePrescription.lean`, `PeriodicReset.lean`, `RankEnergy.lean`, `ComplementaryEnergy.lean`, `ResidueLock.lean`).
- Sparse sampled divisibility cost, annular first-moment density reductions, positive precursor bounds, and patch amplification (`MeshContent.lean`, `AnnularContent.lean`, `PositiveRuns.lean`, `PatchGrowth.lean`).
- Moving-origin binary Newton interpolation, unconditional all-path bending, and quiet-window period bounds (`ExploreNewton.lean`, `BendWindows.lean`).
- Sharp wheel/admissibility obstructions, delayed dyadic-stretched palettes, noisy guarded tile erosion, and dyadic resonance lower bounds (`Periodic.lean`, `Admissibility.lean`, `Wheel210.lean`, `Wheel2310.lean`, `BlockStretch.lean`, `ExploreLab*.lean`).

---

## 3. Reproducing the GPU Verification & Full $10^{17}$ Sweep

Requires an NVIDIA CUDA toolkit (`nvcc`) and one or more CUDA-capable GPUs. By default `Makefile` targets Hopper (`CUDA_ARCH=sm_90`); override for other architectures (e.g., `make CUDA_ARCH=sm_80` for A100 or `make CUDA_ARCH=native`).

### Build and Run the $10^{13}$ Verification + Benchmark Suite

```bash
make CUDA_ARCH=sm_90
TEST_GPU=0 BENCH_GPUS=0,1 ./run_verify_and_bench.sh
```

On an H100 NVL, the contiguous $[2, 10^{13}]$ verification reproduces Odlyzko's 1993 record ($\pi(10^{13}) = 346{,}065{,}536{,}839$, $G = 635$, max gap = $674$) in ~25 seconds alongside all CPU-vs-GPU window tests.

### Run the Contiguous Sweep to $10^{17}$

```bash
GPUS=0,1 LIMIT=100000000000000000 ./run_sweep_1e17.sh
```

The sweep writes monotonic, crash-resumable progress to `checkpoint/blocks.tsv` and milestone summaries to `checkpoint/milestones.log`. Restarting the command automatically resumes from the last committed contiguous frontier (and can also resume upward to higher limits by increasing `LIMIT`).
