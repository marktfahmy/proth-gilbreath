# Proven Results & Attribution Index

This document catalogs every mathematical theorem and computational verification formally proved in this repository (kernel-verified in **Lean 4.36** at trust level 0, `-t0`), distinguishes formal Lean results from companion paper-only analytic/probabilistic results, and attributes all techniques and inputs derived from existing literature.

> **Status of the conjecture:** **Gilbreath's conjecture itself remains open.** This repository provides (1) a formally verified soundness proof and reproducible audit for the computational verification of the conjecture on $[2, 10^{17}]$, and (2) a self-contained Lean 4 library of deterministic reductions, structural inequalities, finite certificates, and explicit obstructions.

---

## Trust & Verification Summary

All Lean 4 proofs in this repository are **self-contained over Lean 4.36 core (`Init`)**, with **zero Mathlib dependency**, **zero imported external Lean proofs**, **zero `sorry`/`admit`/`axiom`/`native_decide`**, and kernel-verified dependencies strictly within Lean's three standard axioms `{propext, Classical.choice, Quot.sound}`:

| Package | Scope | Modules / Files | `-t0` Audited Declarations | Verification Command |
|---|---|---:|---:|---|
| `lean_proof/` | Soundness of the $[2, 10^{17}]$ GPU/CPU verification engine | 58 modules (+ `AxiomsAudit.lean`, `Gilbreath.lean`) | **1,237** | `./lean_proof/verify.sh` |
| `lean_conjecture/` | Analytical reductions, structural theorems, sweep bridges & obstructions | 179 mathematical modules + 12 audit drivers + 2 sweep adapters (+ `Conjecture.lean`) | **1,035** *(verified by `check_axioms.py`)* | `./lean_conjecture/verify.sh` |

*(Formalization tooling: Lean 4 by de Moura and Ullrich [25].)*

---

## Part I — Certified Computational Verification & Soundness (`lean_proof/`)

The Proth–Gilbreath conjecture [14, 18, 30] asserts that for the sequence of primes $p_0 = 2, p_1 = 3, p_2 = 5, \ldots$, iterating $Ta(i) = \lvert a_{i+1} - a_i \rvert$ satisfies $T^k p(0) = 1$ for every $k \ge 1$. Extending Odlyzko's [26] $10^{13}$ verification and early binary-row settlement principle, this repository certifies the conjecture for all $1 \le k < \pi(10^{17}) = 2{,}623{,}557{,}157{,}654{,}233$ (maximum settlement depth $G = 1199$, maximal prime gap $1220$, across `6,209,576` contiguous super-segments).

### Headline Formal Theorem
- **`Gilbreath.gilbreath_algorithm_sound`** (`lean_proof/Gilbreath/MainTheorem.lean`, `EndToEnd.lean`, `AlgorithmAssembly.lean`): Proves that any accepted execution trace of the full modeled GPU/CPU verification pipeline — combining CPU initialization on $[2, 3{,}932{,}160)$, multi-tier mod-30 GPU segmented sieving, exact IEEE-754 `binary16` (`half2`) Pass 2A screening with exact `uint16` Pass 2B fallback, halo-seam gluing, and checkpoint verification — implies the mathematical postcondition `Gilbreath.Problem.GilbreathBelow X` on the certified range.

### Formalized Soundness Layers (`lean_proof/Gilbreath/`)
- **Specification & triangle induction:** `Problem.lean`, `Triangle.lean`, `PrimeFactors.lean`, `InitialGapBounds.lean`.
- **Mod-30 wheel geometry, Barrett arithmetic & sieving:** `WheelBarrett.lean`, `WheelEnumeration.lean`, `WheelPrimality.lean`, `BaseSieve.lean`, `BaseInitialization.lean`, `CpuSieve.lean`, `CpuInterval.lean`, `CpuInitialization.lean`, `CpuExecution.lean`, `SieveBuckets.lean`, `SieveMemory.lean`, `SieveExecution.lean`, `PresieveExecution.lean`, `FineScatterExecution.lean`, `ScatterProjection.lean`, `Phase1Sieve.lean`, `Phase1Host.lean`, `GpuSieveExecution.lean`, `Extraction.lean`, `ExtractionBits.lean`, `AllocationBounds.lean`, `ImplementationSafety.lean`.
- **Phase 2 exact arithmetic (`half2` / `uint16`) & window settlement:** `Binary16.lean`, `Binary64Root.lean`, `RootCorrection.lean`, `Phase2Pass2A.lean`, `Phase2Sparse.lean`, `Phase2Queue.lean`, `Phase2Execution.lean`, `Phase2Host.lean`.
- **Seam gluing, checkpoint chain, digests & spot-checking:** `SuperSegment.lean`, `TaskGeometry.lean`, `WorkDistribution.lean`, `SeamGluing.lean`, `SourceGluing.lean`, `SourceConfiguration.lean`, `GapDigest.lean`, `Trace.lean`, `TraceChain.lean`, `CheckpointHistory.lean`, `RunHistory.lean`, `HostHistory.lean`, `HostCounter.lean`, `HostCoverage.lean`, `RuntimeCounters.lean`, `DiagnosticFields.lean`, `InitialProgram.lean`, `ModeledProgram.lean`, `CertificateAssembly.lean`, `SpotCheck.lean`, `FinalCoverage.lean`.

---

## Part II — Formalized Analytical Reductions, Structural Theorems & Obstructions (`lean_conjecture/`)

Notation throughout: $p_0 = 2$, $P_i = p_{i+1}$ (odd primes), half-gaps $g_i = (P_{i+1} - P_i)/2$, $X(t, i) = T^t g(i)$ (written `h t i` or `d h1 t i` in Lean), full prime gaps $a_j = p_{j+1} - p_j$, $F(t, i) = T^t a(i)$ (`d (d nthPrime 1) t i`), and full left-edge roots $R_t = T^{t+1} p(0) = F(t, 0)$ obeying $R_0 = 1$, $R_{t+1} = \lvert R_t - 2 X(t, 0) \rvert$.

### 1. Finite Certification & Sweep-Bridge Adapters
- **`FiniteCheck.lean`**: Unconditional Lean certification of `GilbreathBelow 256` directly from prime arithmetic.
- **`Defs.lean`, `Bridge.lean`**: Half-gap / full-root reduction (`prime_left_one`, `prime_left_step`) and tail reduction `gilbreath_of_below_and_tail`.
- **`integration/SweepAdapter.lean`**: Proves `sweep_prime_iff`, `sweep_primeCount_eq`, `sweep_below_iff` (`Gilbreath.Problem.GilbreathBelow X ↔ Conjecture.GilbreathBelow X`), and `gilbreath_of_sweep_and_tail`, formally linking `lean_proof/` to `lean_conjecture/`.
- **`integration/NeonSweepAdapter.lean`**: Connects any certified sweep `Gilbreath.Problem.GilbreathBelow X` to `NoShortPeriods` / `NoShortPowerPeriods` combined with `WindowCapTwo`, `LinearStepdown.HStarStepdown`, or `SingleAncestor.SingleAncestorCapTwo` to deduce the full `GilbreathConjecture`.

### 2. Extremal Rigidity, Multiscale Cones & Period-Based Reductions
- **`Extremal.lean`**: Sharp extremal difference-cone rigidity (`extremal_seeds`): in a cone bounded by $M > 0$, the apex equals $M$ if and only if every input lies in $\lbrace 0, M \rbrace$ and the binomially weighted count of $M$'s is odd. In particular, a single entry equal to $1$ in a cone bounded by $2$ forces the apex to be at most $1$.
- **`Multiscale.lean`, `Tail.lean`, `RootLyapunov.lean`, `WindowCompact.lean`**: Multiscale ternary-cone sufficient conditions on prime half-gap rows, Lyapunov root bounds, and compact window settlement.
- **`SublinearCap.lean`, `LinearStepdown.lean`, `SingleAncestor.lean`, `ShallowPrimes.lean`**: Formalizes Observation R, rational-power `NoShortPowerPeriods`, `HStarStepdown`, and `SingleAncestorCapTwo` (`singleAncestor_observation_R_eventual_gilbreath`), showing that excluding short periods of the prime color word $\chi_4(P_i)$ together with a height at most $2$ ancestor or stepdown hypothesis implies eventual (and, bridged with a finite sweep, full) Gilbreath.
  - *Literature context:* In companion paper proofs, the prime-color nonperiodicity premise `NoShortPeriods` is supplied under $\mathrm{GRH}(\chi_4)$ via the prime-race explicit formula for $L(s, \chi_4)$ (Davenport [11], Rubinstein and Sarnak [31], Bennett, Martin, O'Bryant and Rechnitzer [3]).

### 3. Localized Sparse Inverse Theorem, Sorted Endpoint Peeling & Noisy-Guard Erosion
- **`PaletteProjection.lean`**: Localized deterministic inverse criterion (`Tests`, `sparse_inverse`, `fracture`, `project`, `plateau`, `scheduled_palette`): on inputs bounded by $H = 2^M$ with no $L$ consecutive zeros in any row, a nonbinary apex forces a two-valued $\lbrace 0, d \rbrace$ interval ($d \ge 2$) of length $L$ at one of $M$ prescribed rows over a common base of $O(LH^3)$ inputs.
- **`SortedPeel.lean`, `PeelFromCut.lean`**: Sorted endpoint-deletion counting bounds (`pair_box_cover`, `list_cover`, `endpoint_separation`, and restart peeling from a cut `PeelFromCut.cover`): in a product of $n$ adjacent integer pairs, at most $\binom{n + 2H - 3}{n}$ words have a nonbinary apex and source height at most $H$.
- **`GuardDrift.lean`, `ExploreNewton.lean`, `BendWindows.lean`, `BinomialRamp.lean`, `FourStep.lean`, `BlockStretch.lean`, `BlockFibers.lean`, `PaletteWindow.lean`**: Four-row noisy-guard amplitude drift (`guard_path`, `guard_settle`), moving-origin binary Newton interpolation (`moving_newton`), unconditional all-path bending (`BendWindows`), sharp dyadic-endpoint inequality (`BinomialRamp.ramp_exact`, `FourStep.fourth_difference_bound`), exact dyadic repetition identity `BlockStretch.dyadic_stretch` ($T^D E_D v = E_D(Tv)$), and finite prime-window census counts (`PaletteWindow`, `BlockFibers`).
  - *Literature attribution:* The sparse deterministic inverse theorem (`PaletteProjection.lean`) and sorted endpoint-deletion counting bounds (`SortedPeel.lean`, `PeelFromCut.lean`) directly refine and adapt the deterministic inverse and random-model deletion framework introduced by **Chase [6]** and **Chase, Hunter and Tao [7]**. Companion prime-array applications of `PaletteWindow` and `SortedPeel` use classical short-interval and sieve results of **Baker, Harman and Pintz [1]**, **Montgomery and Vaughan [23, 24]**, **Maynard [22]**, and **Koukoulopoulos [19]**.

### 4. Height-Adaptive Persistence, Jump Projections & First-Moment Density Criteria
- **`AdaptivePersistence.lean`**: Adaptive trace survival counts (`cover`, `adaptive`, `maximum_budget`, `path_budget`): on $D$ consecutive rows with heights in $[l, H]$, at most $\sum_{q=l}^H L(q)$ starts fail to retain their height for $L(q)$ steps.
- **`JumpProjection.lean`**: Jump-weighted local potential projections (`project`, `tail_cover`, `anchored`) quantifying how rare large inputs constrain flat stretches along a path.
- **`RankObstructions.lean`, `OddSegmentMass.lean`**: Dyadic jump mismatch transfers (`mass_transfer`, `dyadic_mismatches`, `heavy_sources`, `failure_budget`) and odd-segment path mass bounds (`paid_of_equal`, `segment_budget`).
- **`MeshContent.lean`, `AnnularContent.lean`, `PositiveRuns.lean`, `PatchGrowth.lean`, `OrigamiFold.lean`, `PathEnergy.lean`, `BoundaryDensity.lean`, `RibbonTransfer.lean`, `ShortWindowRoot.lean`**: Divisibility propagation along larger-parent chains (`MeshContent.chain`), annular first-moment density bounds (`AnnularContent.annulus`, `census`) supporting the classification of stationary finite-first-moment arrays, and ribbon/path energy inequalities.
  - *Literature context:* Companion RH applications of `AdaptivePersistence`, `JumpProjection`, and `RankObstructions` combine these finite theorems with the RH prime-gap bound of **Carneiro, Milinovich and Soundararajan [5]** and the Selberg mean-value estimate of **Selberg [32]** in the explicit form of **Cully-Hugill and Dudek [10]**.

### 5. Fixed Disjoint Windows, Quadratic Minor Propagation & Carry-Sensitive Turn Bounds
- **`MinorSplit.lean`**: Arbitrary-dimension complementary binary support split (`MinorSplit.split`): a single interior odd $J \times J$ minor at delay $0$ forces complementary occupied parity-class counts $s(P) \ge 2^d$, $s(Q) \ge 2^{J-d}$ at every dyadic stride doubling, yielding at least $(B/4)^{\log_2 C_J}/J!$ odd minor incidences across delays $0 \le \delta < B/4$ ($C_J = 2^{\lfloor J/2\rfloor} + 2^{\lceil J/2\rceil}$; in particular at least $B^2/32$ odd $h^2$-multiples for $J = 2$ on an odd plateau of height $h$).
- **`TurnRows.lean`, `TurnDefects.lean`, `TurnMinors.lean`, `TurnAggregate.lean`, `TurnLift.lean`, `TurnGreedyCode.lean`, `TurnCode.lean`, `TurnDistance.lean`, `TurnDimension.lean`, `TurnSpan.lean`, `TurnMatrix.lean`, `TurnTileRank.lean`**: Simultaneous greedy extraction (`TurnRows.replace_rows`, `space`, `prefixes`, `fixed`) selecting $J$ fixed, $2B$-separated spatial windows whose binary row codes retain minimum distance at least $1 + \lfloor F / 2^{\nu(\delta)} \rfloor$ simultaneously across all delays $0 \le \delta < B$, together with ordered-pivot minor counts (`TurnMinors.many`, `packing`, `TurnAggregate.across`) and invariance under arbitrary integer masks preserving multiples of the plateau height (`TurnDefects.fixed_tests`, e.g., $m_{\ast}(y) = y\mathbf{1} _ {y \ge 3}$).
- **`TurnSplit.lean`, `TurnProfile.lean`, `TurnCarry.lean`, `TurnCertificate.lean`**: Exact popcount-stratified turn bound $\binom{J+k-1}{k}$ (`TurnProfile.layer`) on any odd-observed path segment with $s$ odd base sites, and the translation-invariant carry-sensitive turn bound (`TurnCarry.translated`, `TurnCertificate.test`),

  $$
  \sum_{\text{turns at } i} \left(\frac{11}{12}\right)^{\nu(y+i)} \le 14(156^J - 1),
  $$

  valid for every offset $y \ge 0$ independently of segment length.
- **`TurnAtlas.lean`, `TurnPathRank.lean`, `TurnBalance.lean`, `TurnBudget.lean`, `TurnProjection.lean`, `TurnPacking.lean`, `TurnPairs.lean`, `TurnLanes.lean`, `ShiftMaskSum.lean`, `ShiftMaskMass.lean`, `ShiftMaskBudget.lean`, `BendWeight.lean`, `HighBends.lean`, `LucasWindow.lean`, `MovingFaces.lean`**: Adaptive sign-block dictionary compression (`TurnAtlas.assemble`, `prime_dictionary`), movement-vs-drop budget (`TurnBalance.budget`, `dyadic`), and supporting shift-mask / binary-binomial parity lemmas (using Frobenius / **Lucas [21]**).

### 6. Divisor-Birth Exclusions, Folded Coset Bounds & Signed Period Lifts
- **`PrecursorFold.lean`, `BirthSpacing.lean`**: Exact interval decomposition of iterated absolute-difference folds with arbitrary exposure cutoffs (`PrecursorFold.distribution`, `lock`) and the residue-coset counting bound (`BirthSpacing.separated`, `coset`: $q \cdot \lvert\lbrace \text{hits in } [a, a+n)\rbrace\rvert \le n + (q-1)2^m$ after $m$ folds).
- **`BirthPeriod.lean`**: Arbitrary-modulus signed forward-difference annihilator (`integrate`, `annihilator`) for periodic comparison-sign multipliers below a constant-residue row, and exact power-of-3 site-period transfer (`ternary`) at every depth.
- **`RunBirth.lean`, `PowerBands.lean`**: Finite divisible-run precursor birth and power-of-two gcd descent.
  - *Literature context:* Combined in the companion paper with **Maynard [22]**, **Montgomery and Vaughan [23]**, and the Siegel–Walfisz theorem (**Davenport [11, Ch. 22]**), `BirthSpacing` and `PrecursorFold` yield the unconditional growing-depth all-modulus exclusion ($\gcd(T^{m+1}g) = 1$ simultaneously for all $0 \le m \le c\log\log x$ on $(x, 2x]$, and on $x^{1/2+\varepsilon}$ bands under RH + Dirichlet GRH).

### 7. Fixed-Column Strip Potential, East-Edge Service & Multi-Ray Boundary Balance
- **`StripPotential.lean`, `StripCensus.lean`**: Finite interval-maximum potential bounds (`StripPotential.drive`, `StripCensus.census`) proving that covering nonbinary times on any fixed column $J$ by intervals with $\sum_I (\lvert I \rvert + Q_I) = o(N)$ and vanishing long-zero density forces natural density $1$ of $R_t = 1$ and binary entries on columns $0, \ldots, J$.
- **`EastService.lean`, `EastDepth.lean`, `EastEnergy.lean`**: Exact excess-absorption identity along a binary suffix (`EastService.append_suffix`: $(E_{n+1}(K+t)-1) _ {+} = ((E_{n+1}(K)-1) _ {+} - \sum_{j<t} E_n(K+j)) _ {+}$), settlement-depth characterization (`EastDepth`), and cancellation accounting (`EastEnergy`).
- **`RayTest.lean`, `RayJoint.lean`**: Finite multi-ray boundary balance inequalities (`RayTest.twoRays`, `RayJoint`), converting exact or modulo-4 ray frequencies plus $o(N)$ excess into lower unit-root densities of $3/4$ (2 rays) and $k/(k+1)$ ($k$ rays).
  - *Literature attribution:* The interior-ray frequency framework formalized by `RayTest.lean` and `RayJoint.lean` is derived from the prime-ray conjectures and filtered-ray analysis of **Bhat, Cobeli and Zaharescu [4]**.
- **`MarkerSquares.lean`, `BoundaryPairs.lean`, `WindowReturn.lean`, `DyadicMargins.lean`**: Integer-marker square reductions, two-step and arbitrary-window optimal return balances, and dyadic margin bounds.

### 8. Shallow Prediction, Corridor Content & Multiscale Divisor Grid
- **`SparseForecast.lean`, `SiblingCensus.lean`**: Finite union and family counting bounds (`endpoint_union`, `family_bound`, `covered`) for simultaneous shallow prime-window predictions and sibling peeling.
- **`DivisorGrid.lean`, `GridTest.lean`, `ConeContent.lean`, `GridExposure.lean`**: Coherent multiscale height-ceiling certificates (`DivisorGrid.ceiling_certificate`, `odd_stretch_prime`) independent of path guessing, corridor gcd-1 content propagation (`ConeContent`), and first-disclosure exposure bounds (`GridExposure`).

### 9. Quadratic Boolean Phase / Walsh-Quantization Core
- **`LowTableBent.lean`, `SignedRadix.lean`, `WalshBudget.lean`**: Finite bent-table, signed-radix, and Walsh-quantization budget lemmas supporting the $\mathrm{GRH}(\chi_4)$ obstruction showing that the first $K$ odd prime signs $\chi_4(P_i)$ differ from every quadratic Boolean phase $(-1)^{Q(x)}$ at $\Omega(\sqrt{K\log K}/\log(K\log K))$ ranks.

### 10. Reset, Trace Prescription & Spectral Energy Tools
- **`TracePrescription.lean`, `PeriodicReset.lean`, `RankEnergy.lean`, `ComplementaryEnergy.lean`, `ResidueLock.lean`**: Sliding-window binary trace prescription, dyadic periodic zero-row resets, two-scale rank energy, complementary filter energy, and interior-seed residue locking.

### 11. Unconditional Prime-Lag Density, Exact Zero Abundance & Diagonal-Maximum Criteria
- **`PrimeSpacingMass.lean`**: Self-contained elementary Chebyshev-type prime upper bound (`estimate`, `dyadic`, `subquadratic`), proving $p_N \le (4b + 8)N$ for $1 \le N \le 2^b$ directly from consecutive-integer divisibility without external analytic inputs.
- **`SparseOrigins.lean`, `LagDensity.lean`**: Unconditional positive-path packing (`SparseOrigins.cleared`, `sparse`, `source_bound`, `prime_sparse`) and the fully Lean-verified **unconditional natural-density-zero theorem for short-lag prime rows** (`LagDensity.finite`, `LagDensity.prime_shortLag`): writing $v_s = s - j_s$ for the vertical lag from the selected raw prime gap $j_s$ of $R_s$, the row set $\lbrace s \ge 0 : (v_s + 1)^2(\lceil\log_2(s+1)\rceil + 2)^2 \le s \rbrace$ (including all $v_s \le s^{1/2-\varepsilon}$) has natural density $0$.
- **`SkewBarrier.lean`**: Matching sharp $\sqrt{N}$ scale barrier (`SkewBarrier.nonunit`, `SkewBarrier.sharp`): for every dyadic $D = 2^b \ge 2$, an explicit bounded parity-matched sequence ($a_0 = 1$, $a_{i+1} \in \lbrace 4, 10 \rbrace$) obeys $R_s = 3$ and lag $s - j_s \le 4D$ for every $1 \le s \le D^2$, proving that $\sqrt{N}$ lag is sharp for bounded-gap/parity-only arguments.
- **`EastScarcity.lean`, `LeftZeros.lean`**: Finite zero-abundance inequalities for diagonals (`EastScarcity.pair`, `trace`, `count`, `EastScarcity.prime_bound`: inside a $\lbrace 0, q \rbrace$-capped cone on $[m, e]$, $x - m + 1 \le Z_x + (y - x + 1)Z_y$, yielding $\lvert\lbrace x < N : Z_x \le K \rbrace\rvert \le \lfloor N/D\rfloor + 1 + AV + NGA/V + G\sum_{j<N, a_j>A} a_j$) and left-boundary row prefixes (`LeftZeros.pair`, `LeftZeros.count`: on $[\max(0, h-L), h)$ with raw cap $H$, $\lvert\lbrace r : Z(r, L) \le K \rbrace\rvert \le \lfloor L/D\rfloor + 1 + (G+1)(3H+1)$).
- **`EastCompression.lean`, `EastCensus.lean`, `HarmonicTest.lean`, `EastPlateau.lean`, `StraightSources.lean`**: Four deterministic density-one / source-scarcity reductions:
  - Right-endpoint exposure census (`EastCompression.trace`, `EastCompression.prime_bound`, `EastCompression.prime_density`), bounding $B(N)$ by a single raw-endpoint set $E_L(N)$ plus a truncated large-gap tail.
  - Weighted harmonic lag inequality (`HarmonicTest.prime_lag`), proving $\sum_{r=1}^{S+1} (1 - I(S+1-r, r))/r \le \sum_{p=2}^{\lfloor G/2\rfloor} 3/(2p-3)$ on every failed prime root $R_S \ge 3$ with selected raw gap $G$.
  - Single-cut first-maximum delay criterion (`EastPlateau.plateau`, `transition`, `budget`, `gap`, `census`, `EastPlateau.prime_bound`): $B(N) \le t + J(t, D, N) + D\sum_{k<N-t}(F(t, k)-2) _ {+}$.
  - Exponential straight-source prediction (`StraightSources.propagated`, `pair`, `StraightSources.predict`): $m+1$ vertical sources at $p_0 < \dots < p_m$ satisfy $0 < F(U, p_m) \le 2^{p_m - p_0} B^{-m} a_{p_0}$.
  - *Literature context:* Companion paper bounds combine `EastScarcity`, `EastCensus`, and `LagDensity` with the mean-square and large-gap prime estimates of **Stadlmann [33]** and **Järviniemi [16]**, `LeftZeros` and `HarmonicTest` with the prime-gap bound of **Baker, Harman and Pintz [1]**, and `StraightSources` with the large sieve of **Montgomery and Vaughan [23]**.

### 12. Wheel, Admissibility, Parity-Lift & Structural Obstructions
- **`Periodic.lean`, `Admissibility.lean`, `WheelLaw.lean`, `ShallowWheel.lean`, `Wheel210.lean`, `Wheel2310.lean`, `WheelGeneral.lean`, `SeparatingWheels.lean`, `AdmissibleBlocks.lean`, `DicksonBlocks.lean`, `SieveBarrier.lean`**:
  - Sharp mod-30 wheel threshold (`Periodic.lean`): for increasing odd-tail sequences passing the mod-30 wheel, cap $8$ with success through row $10$ forces success forever, while cap $10$ admits an explicit family first failing at row $18 + 8k$ with entry $3$.
  - Simultaneous all-prime admissibility delayed-failure constructions (`Admissibility.lean`, `DicksonBlocks.lean`, `SieveBarrier.lean`).
- **`BoundedLifts.lean`**: Arbitrary-parity lift theorem (`recurrent_parity_lift`): every prescribed sign/parity sequence can coexist with arbitrarily late large column-zero failures, proving that parity information alone cannot decide the conjecture.
- **Additional structural lemmas & finite witnesses:** `Obstructions.lean`, `Pascal.lean`, `PascalPeak.lean`, `CapFour.lean`, `CapFourPulse.lean`, `FiveWall.lean`, `StripWall.lean`, `TwoUnitPath.lean`, `BinaryReset.lean`, `BoundaryContinuation.lean`, `ColorGraft.lean`, `ResidueGraft.lean`, `ColorPacking.lean`, `ColorWindows.lean`, `ResidueWindows.lean`, `Coupled.lean`, `DeepBlockEntropy.lean`, `DiagonalDivergence.lean`, `DiagonalProjection.lean`, `DyadicFirewall.lean`, `Edge.lean`, `Erosion.lean`, `ExcursionSource.lean`, `ExploreLab.lean`, `ExploreLabGrid.lean`, `ExploreLabScale.lean`, `ExploreLabTile.lean`, `FoldInterval.lean`, `GreedyFootprint.lean`, `HexParity.lean`, `HybridErasure.lean`, `JetAmplitude.lean`, `LacunaryMarker.lean`, `MersenneBlocks.lean`, `MersenneHistory.lean`, `PackedHex.lean`, `PairFibers.lean`, `PhaseEight.lean`, `PhaseRecurrence.lean`, `PrimeAttainment.lean`, `PrimeCensus.lean`, `PrimeCertificates.lean`, `PrimeExitWave.lean`, `PrimeLandmarks.lean`, `PrimeMaximum.lean`, `PrimeWitnessData.lean`, `PulseOrbit.lean`, `RecordLoss.lean`, `Residues.lean`, `ReturningMultiple.lean`, `RootContent.lean`, `RootExit.lean`, `RootWindows.lean`, `SharpConstellations.lean`, `SieveSquare.lean`, `SourceDiagonal.lean`, `SourceEscape.lean`, `SourceResidueLoss.lean`.

---

## Part III — Companion Paper-Only Analytical & Probabilistic Results (Not Formalized in Lean)

The formal Lean theorems in `lean_conjecture/` supply the deterministic/finite cores for a broader set of paper proofs (not checked by Lean). For transparency and proper attribution, the main analytic and probabilistic results and their external literature dependencies are summarized below:

1. **Unconditional positive-density large-loss fixed triangles:** For every fixed $k \ge 4$ and $C > 0$, a positive proportion of prime starts in $(x, 2x]$ yield $k$-prime triangles where every cell and every larger-parent step exceeds $C\log x$, and no three consecutive entries in any row agree in a nonzero class modulo any $q \ge 2$.
   - *Derived from:* Adapts the adjacent-dimension square-sieve cancellation of **OpenAI [27]** (*Positive lower density of large prime gaps*, §§3–5).
2. **Unconditional & short-interval growing-depth all-modulus exclusion:** On $(x, 2x]$ unconditionally (combining `BirthSpacing`/`PrecursorFold` with **Maynard [22]**, **Montgomery and Vaughan [23]**, and **Davenport [11]**), $\gcd(T^{m+1}g) = 1$ simultaneously for all $0 \le m \le c\log\log x$. Prospective short-interval extensions shrink the interval length $H = x^\alpha$ via hybrid zero-density estimates to $\alpha > 7/12$ (everywhere) and $\alpha > 1/6$ (almost everywhere) classically (**Koukoulopoulos [19]**, **Pintz [29]**, **Khale [17]**), to $\alpha > 17/30$ and $\alpha > 2/15$ using **Chen, Gupta and Li [8]**, and to $\alpha > 1/2$ (everywhere) / $\alpha > 0$ (almost everywhere) under RH + Dirichlet GRH.
3. **$\mathrm{GRH}(\chi_4)$ & RH deep structural theorems:** Translated prime-color separation on recurring dyadic scales, fixed-window odd $h^J$-minor counts (at least $B^2/32$ for $J=2$) with growing drop budget $\frac{1-o(1)}{2J+1}\log_2\log\log S$, quadratic Boolean phase separation, and row-maximum persistence under RH + $\mathrm{GRH}(\chi_4)$ (using **Rubinstein and Sarnak [31]**, **Bennett, Martin, O'Bryant and Rechnitzer [3]**, **Carneiro, Milinovich and Soundararajan [5]**, **Selberg [32]**, and **Cully-Hugill and Dudek [10]**).
4. **Comparison, conditional-prime & deletion barriers:**
   - Under Dirichlet GRH (using martingale/concentration bounds [15], and Cramér's gap bound [9] for the translated birth barrier), comparison sequences matching all-modulus progression counts, gap-moment bounds, and sign profiles while producing persistent maxima, column-zero dyadic spikes, or translated primitive-corridor births of height-$3$ plateaus.
   - Under quantitative growing-order Hardy–Littlewood conjectures of **Kuperberg [20]** ($b=3$) and **Tao [34]** ($b=5$), explicit strings of genuine consecutive primes whose complete rows $0, \ldots, m$ have $\gcd = 1$ followed by birth of $3$ at depth $m \asymp (\log\log x)^2/\log\log\log x$, alongside typical-start $\gcd = 1$ corridors through depth $a(\log\log x)^b$.
   - Almost-sure eventual settlement in the dependent random residue sieve of **Banks, Ford and Tao [2]** (using the dimension-two lower sieve of **Diamond and Halberstam [12]**; compare **Chase, Hunter and Tao [7]** and **Perez Ibarra and Flores Rodriguez [28]**), and unconditional sparse prime-deletion constructions yielding eventual unit roots ($O(x^{21/40})$ deletions via **Koukoulopoulos [19]**) or linearly growing roots ($O(x/\log^2 x)$ deletions; localized test obstruction via **Harman**/**Grimmelt [13]**).
5. **Unconditional quantitative zero abundance & prime-lag/source sharpenings:**
   - **Diagonal exact zeros (`EastScarcity` + Stadlmann [33] / Järviniemi [16]):** For every $0 \le \kappa < 0.18$, all but $o(N)$ of the first $N$ prime diagonals contain more than $N^\kappa$ exact zeros (moreover $\lvert\lbrace x < N : Z_x \le K \rbrace\rvert \ll _ {\varepsilon} (K+1)N^{0.82+\varepsilon}$); delaying the count to depths $r \ge N^\tau$ using **Järviniemi [16, Theorem 1.2]** preserves more than $N^\kappa$ zeros for $0 \le \kappa < 0.10$ and $\tau < 0.87 - \kappa/2$ (in particular, almost every diagonal still contains a zero after depth $N^{0.86}$).
   - **Left-boundary row zeros (`LeftZeros` + Baker, Harman and Pintz [1]):** For any $21/40 < \lambda \le 1$ and $0 \le \kappa < \lambda - 21/40$ (e.g., $\lambda = 0.8, \kappa = 0.27$), all but $o(N)$ of the first $N$ prime difference rows contain at least $N^\kappa$ exact zeros within their first $\lfloor N^\lambda\rfloor + 1$ entries (equivalently at least $\tfrac{1}{2} N^\kappa$ disjoint equal adjacent pairs in the preceding row).
   - **Sharpened lag/source bounds & density-one reductions:** Combining `SparseOrigins`/`LagDensity` with **Stadlmann [33, Theorem 1]** removes the logarithm to give density zero for every lag $v_s = o(\sqrt{N})$, while `EastCensus` + **Stadlmann [33]** reduces density-one Gilbreath to $\lvert E_{\lfloor N^\theta\rfloor}(N)\rvert = o(N)$ for any $0 < \theta < 0.59$ and `HarmonicTest` + **Baker, Harman and Pintz [1]** yields at least $(\tfrac{17}{80} - o(1))\log S$ marked harmonic lag weight per failed root. Combining `StraightSources` with **Montgomery and Vaughan [23]** bounds the number of distinct raw prime gaps feeding long low-turn positive paths, paired with an explicit example showing a single raw gap can feed $\Omega(N)$ nonunit rows even with primitive shallow rows.

---

## References

1. R. C. Baker, G. Harman, and J. Pintz, *The difference between consecutive primes, II*, Proc. London Math. Soc. (3) **83** (2001), 532–562. https://doi.org/10.1112/plms/83.3.532
2. W. Banks, K. Ford, and T. Tao, *Large prime gaps and probabilistic models*, arXiv:1908.08613 (2019).
3. M. A. Bennett, G. Martin, K. O'Bryant, and A. Rechnitzer, *Counting zeros of Dirichlet $L$-functions*, Math. Comp. **90** (2021), 1455–1482. https://arxiv.org/abs/2005.02989
4. R. N. Bhat, C. Cobeli, and A. Zaharescu, *Filtered rays over iterated absolute differences on layers of integers*, arXiv:2309.03922 (2023), https://arxiv.org/abs/2309.03922, and *On Quasi-Periodicity in Proth-Gilbreath Triangles*, arXiv:2307.11776 (2023), https://arxiv.org/abs/2307.11776.
5. E. Carneiro, M. B. Milinovich, and K. Soundararajan, *Fourier optimization and prime gaps*, Comment. Math. Helv. **94** (2019), 533–568. https://arxiv.org/abs/1708.04122
6. Z. Chase, *A random analogue of Gilbreath's conjecture*, Math. Ann. **388** (2024), 2611–2625. https://doi.org/10.1007/s00208-023-02579-w
7. Z. Chase, Z. Hunter, and T. Tao, *Gilbreath's conjecture: a Cramér random model and a deterministic analysis*, arXiv:2607.08712 (2026). https://arxiv.org/abs/2607.08712
8. B. Chen, R. Gupta, and J. Li, *Large value estimates for Dirichlet polynomials with characters and zero density of Dirichlet $L$-functions*, arXiv:2507.08296 (2025).
9. H. Cramér, *On the order of magnitude of the difference between consecutive prime numbers*, Acta Arith. **2** (1936), 23–46. https://doi.org/10.4064/aa-2-1-23-46
10. M. Cully-Hugill and A. W. Dudek, *An explicit mean-value estimate for the prime number theorem in intervals*, J. Aust. Math. Soc. **117** (2024), 1–15. https://doi.org/10.1017/S1446788723000113
11. H. Davenport, *Multiplicative Number Theory*, 3rd ed. (revised by H. L. Montgomery), Graduate Texts in Mathematics **74**, Springer, New York, 2000.
12. H. G. Diamond and H. Halberstam, *A Higher-Dimensional Sieve Method*, Cambridge Tracts in Mathematics **177**, Cambridge University Press, 2008.
13. L. Grimmelt, *A new bound on the largest prime factor of $p - 1$*, arXiv:1910.05187 (2019).
14. R. K. Guy, *Unsolved Problems in Number Theory*, 3rd ed., Springer, New York, 2004, Problem A10. https://doi.org/10.1007/978-0-387-26677-0
15. W. Hoeffding, *Probability inequalities for sums of bounded random variables*, J. Amer. Statist. Assoc. **58** (1963), 13–30; K. Azuma, *Weighted sums of certain dependent random variables*, Tohoku Math. J. (2) **19** (1967), 357–367.
16. O. Järviniemi, *On large differences between consecutive primes*, arXiv:2212.10965 (2022). https://arxiv.org/abs/2212.10965
17. T. Khale, *An explicit Vinogradov–Korobov zero-free region for Dirichlet $L$-functions*, arXiv:2210.06457 (2022).
18. R. B. Killgrove and K. E. Ralston, *On a conjecture concerning the primes*, Math. Tables Aids Comput. **13** (1959), 121–122. https://doi.org/10.1090/S0025-5718-59-99262-2
19. D. Koukoulopoulos, *Primes in short arithmetic progressions*, Int. J. Number Theory **11** (2015), 1499–1521. https://arxiv.org/abs/1405.6592
20. V. Kuperberg, *Odd moments in the distribution of primes*, arXiv:2210.09775 (2022).
21. É. Lucas, *Théorie des fonctions numériques simplement périodiques*, Amer. J. Math. **1** (1878), 184–240, 289–321. https://doi.org/10.2307/2369308
22. J. Maynard, *Dense clusters of primes in subsets*, Compos. Math. **152** (2016), 1517–1554. https://doi.org/10.1112/S0010437X16007296
23. H. L. Montgomery and R. C. Vaughan, *The large sieve*, Mathematika **20** (1973), 119–134. https://doi.org/10.1112/S0025579300004708
24. H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*, Cambridge Studies in Advanced Mathematics **97**, Cambridge University Press, 2007. https://doi.org/10.1017/CBO9780511618321
25. L. de Moura and S. Ullrich, *The Lean 4 theorem prover and programming language*, in *Automated Deduction – CADE 28*, LNCS **12699**, Springer, Cham, 2021, 625–635. https://doi.org/10.1007/978-3-030-79876-5_37
26. A. M. Odlyzko, *Iterated absolute values of differences of consecutive primes*, Math. Comp. **61** (1993), 373–380. https://doi.org/10.1090/S0025-5718-1993-1182247-7
27. OpenAI, *Positive lower density of large prime gaps*, preprint, 25 September 2026. https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Positive-lower-density-of-large-prime-gaps-September-25-2026/main.pdf
28. M. E. Perez Ibarra and J. Flores Rodriguez, *Gilbreath's conjecture for a sieved random set: Granville's model*, arXiv:2612.17568 (2026). https://arxiv.org/abs/2612.17568
29. J. Pintz, *Some new density theorems for Dirichlet $L$-functions*, arXiv:1804.05552 (2018).
30. F. Proth, *Sur la série des nombres premiers*, Nouv. Corresp. Math. **4** (1878), 236–240.
31. M. Rubinstein and P. Sarnak, *Chebyshev's bias*, Experiment. Math. **3** (1994), 173–197. https://doi.org/10.1080/10586458.1994.10504289
32. A. Selberg, *On the normal density of primes in small intervals, and the difference between consecutive primes*, Arch. Math. Naturvid. **47** (1943), 87–105.
33. J. Stadlmann, *On the mean square gap between primes*, arXiv:2212.10867 (2022). https://arxiv.org/abs/2212.10867
34. T. Tao, *Large gaps between consecutive prime numbers containing perfect $k$-th powers of primes*, arXiv:2308.07205 (2023).
