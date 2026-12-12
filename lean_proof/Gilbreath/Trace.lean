import Std

namespace Gilbreath.Trace

def segInts : Nat := 1966080

structure Config where
  nseg : Nat
  ppriv : Nat
  pcut : Nat
  pmed : Nat
  screenSteps : Nat
  maxSteps : Nat
  gpuCount : Nat
  deriving DecidableEq, Repr

def productionConfig : Config := ⟨8192, 256, 98304, 500000, 384, 4096, 2⟩

/-- Intended structural restrictions. Distinct device identities, successful allocations,
    source/binary provenance and correct runtime execution are separate obligations. -/
def ConfigValid (c : Config) : Prop :=
  2 ≤ c.nseg ∧ c.nseg ≤ 8192 ∧
  71 ≤ c.ppriv ∧ c.ppriv ≤ c.pcut ∧ c.pcut ≤ c.pmed ∧ c.pmed ≤ 1000004096 ∧
  98304 ≤ c.pcut ∧ 500000 ≤ c.pmed ∧
  (c.screenSteps = 256 ∨ c.screenSteps = 384) ∧ c.maxSteps = 4096 ∧ 0 < c.gpuCount ∧ c.gpuCount ≤ 1024

instance (c : Config) : Decidable (ConfigValid c) := by
  unfold ConfigValid
  infer_instance

theorem production_config_valid : ConfigValid productionConfig := by decide

/-- Typed numeric fields of SuperSegResult. Timings and device identity do not
    participate in mathematical acceptance; source dispatch is explicit in SourceConfiguration. -/
structure Record where
  sid : Nat
  coreL : Nat
  coreH : Nat
  haloH : Nat
  corePrimes : Nat
  haloPrimes : Nat
  firstP : Nat
  firstSegLastP : Nat
  firstSegCount : Nat
  coreLastP : Nat
  haloFirstP : Nat
  haloLastP : Nat
  maxGap : Nat
  kWindow : Nat
  coreMaxK : Nat
  gapDigest : Nat
  unresolved : Nat
  overflow : Nat
  deriving DecidableEq, Repr

/-- CPU halo metadata is not printed in the CPU INIT line. It can be recovered
    from the first record after successful seam checking, or recomputed independently.
    This structure describes the required input, not a claim that all fields are logged. -/
structure Initial where
  corePrimes : Nat
  haloPrimes : Nat
  haloFirstP : Nat
  haloLastP : Nat
  kWindow : Nat
  coreMaxK : Nat
  maxGap : Nat
  firstColumnThrough : Nat
  firstColumnPassed : Bool
  settled : Bool
  deriving DecidableEq, Repr

structure RunTrace where
  initial : Initial
  records : List Record
  deriving DecidableEq, Repr

def finalK (t : RunTrace) : Nat :=
  t.records.foldl (fun k r => max k r.kWindow) t.initial.kWindow

def recordChecks (r : Record) : Prop :=
  r.unresolved = 0 ∧ r.overflow = 0 ∧
  1 ≤ r.kWindow ∧ r.kWindow ≤ 4096 ∧
  1 ≤ r.coreMaxK ∧ r.coreMaxK ≤ r.kWindow ∧
  r.maxGap ≤ 4096 ∧ r.maxGap % 2 = 0 ∧
  r.coreL < r.coreH ∧ r.coreH ≤ r.haloH ∧
  r.firstSegCount ≤ r.corePrimes ∧
  (r.haloH = r.coreH → r.haloPrimes = 0)

instance (r : Record) : Decidable (recordChecks r) := by
  unfold recordChecks
  infer_instance

/-- A finite, executable exact-geometry and seam chain; end-of-trace requires X. -/
def chainCheck (X span sid frontier prevFirst prevLast prevCount : Nat) : List Record → Bool
  | [] => frontier == X
  | r :: rs =>
    let expectedH := min X (frontier + span)
    let expectedHaloH := min X (expectedH + segInts)
    (r.sid == sid && r.coreL == frontier && r.coreH == expectedH &&
     r.haloH == expectedHaloH && r.firstP == prevFirst &&
     r.firstSegLastP == prevLast && r.firstSegCount == prevCount) &&
    chainCheck X span (sid+1) r.coreH r.haloFirstP r.haloLastP r.haloPrimes rs

/-- Decidable observable certificate conditions. EndToEnd connects these to
    primality and GPU arithmetic using a separate modeled execution history. -/
def CertificateConditions (X : Nat) (c : Config) (t : RunTrace) : Prop :=
  ConfigValid c ∧ 2*segInts < X ∧ X ≤ 10^18 ∧ X % 2 = 0 ∧
  t.initial.firstColumnPassed = true ∧ t.initial.settled = true ∧
  2 ≤ t.initial.corePrimes ∧ 1 ≤ t.initial.kWindow ∧
  finalK t ≤ 4096 ∧ finalK t ≤ t.initial.firstColumnThrough ∧
  finalK t ≤ t.initial.haloPrimes ∧
  (∀ r ∈ t.records, recordChecks r ∧
    (r.coreH < r.haloH → finalK t ≤ r.haloPrimes)) ∧
  chainCheck X ((c.nseg-1)*segInts) 0 segInts
    t.initial.haloFirstP t.initial.haloLastP t.initial.haloPrimes t.records = true

instance (X : Nat) (c : Config) (t : RunTrace) : Decidable (CertificateConditions X c t) := by
  unfold CertificateConditions
  infer_instance

def certificateCheck (X : Nat) (c : Config) (t : RunTrace) : Bool :=
  decide (CertificateConditions X c t)

theorem certificateCheck_iff (X : Nat) (c : Config) (t : RunTrace) :
    certificateCheck X c t = true ↔ CertificateConditions X c t := by
  simp [certificateCheck]

theorem checked_global_obligations {X : Nat} {c : Config} {t : RunTrace}
    (h : certificateCheck X c t = true) :
    finalK t ≤ 4096 ∧ finalK t ≤ t.initial.firstColumnThrough ∧
    finalK t ≤ t.initial.haloPrimes ∧
    ∀ r ∈ t.records, r.coreH < r.haloH → finalK t ≤ r.haloPrimes := by
  have hc := (certificateCheck_iff X c t).mp h
  rcases hc with ⟨_, _, _, _, _, _, _, _, hk, hp, hh, hr, _⟩
  exact ⟨hk, hp, hh, fun r hm hhalo => (hr r hm).2 hhalo⟩

def lastFrontier (start : Nat) : List Record → Nat
  | [] => start
  | r :: rs => lastFrontier r.coreH rs

theorem checked_chain_reaches_target (X span sid frontier pf pl pc : Nat) (rs : List Record)
    (h : chainCheck X span sid frontier pf pl pc rs = true) :
    lastFrontier frontier rs = X := by
  induction rs generalizing sid frontier pf pl pc with
  | nil => simpa [chainCheck, lastFrontier] using h
  | cons r rs ih =>
    simp only [chainCheck, Bool.and_eq_true] at h
    exact ih (sid+1) r.coreH r.haloFirstP r.haloLastP r.haloPrimes h.2

theorem checked_trace_reaches_target {X : Nat} {c : Config} {t : RunTrace}
    (h : certificateCheck X c t = true) : lastFrontier segInts t.records = X := by
  have hc := (certificateCheck_iff X c t).mp h
  rcases hc with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hchain⟩
  exact checked_chain_reaches_target X ((c.nseg-1)*segInts) 0 segInts
    t.initial.haloFirstP t.initial.haloLastP t.initial.haloPrimes t.records hchain

/-- Literal arithmetic endpoint of the sparse loop s<4096, next row s+2. -/
theorem sparse_loop_last_row : (4095 : Nat) < 4096 ∧ 4095+2 = 4097 := by decide

/-- A small counterexample to inferring the final halo bound from incremental checks. -/
def incrementalHalos (current : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (rowK, haloCount) :: rs =>
    decide (max current rowK ≤ haloCount) && incrementalHalos (max current rowK) rs

theorem incremental_checks_do_not_recheck_earlier_halos :
    incrementalHalos 1 [(2,2),(3,3)] = true ∧ ¬ ((3 : Nat) ≤ 2) := by decide

theorem initial_halo_is_not_checked_incrementally :
    incrementalHalos 1 [(2,2)] = true ∧ ¬ ((2 : Nat) ≤ 1) := by decide

theorem uncorrected_reciprocal_is_not_exact :
    (71 * (2^32 / 71)) / 2^32 = (0 : Nat) ∧ (71 : Nat)/71 = 1 := by decide

end Gilbreath.Trace
