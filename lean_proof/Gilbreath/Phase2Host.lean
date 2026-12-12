import Gilbreath.Phase2Execution
import Gilbreath.FinalCoverage

set_option maxRecDepth 10000

namespace Gilbreath.Phase2Host
open Gilbreath.Phase2Execution

/-- eff_s0 dispatch in the fast source branch. Unsupported values are excluded below. -/
def registers (effS0 : Nat) : Nat := if effS0 = 384 then 44 else 40

def totalBlocks (total : Nat) : Nat := (total+1023)/1024

def coreBlocks (total core : Nat) (hasHalo : Bool) : Nat :=
  if core = 0 then 0 else if hasHalo then (core+1023)/1024
  else if total ≤ 4352 then 1 else (total-4352+1023)/1024

def shifted (input : Nat → Nat) (start : Nat) : Nat → Nat := fun i => input (start+i)
def tileLength (total b : Nat) : Nat := min 5376 (total-1024*b)

/-- The two independent half2 outputs of each source warp. -/
def pairedFlags (input : Nat → Nat) (total effS0 warp : Nat) : Bool × Bool :=
  (rawBlockFlag (registers effS0) effS0 total (2*warp) input,
   rawBlockFlag (registers effS0) effS0 total (2*warp+1) input)

def screenFlags (input : Nat → Nat) (total effS0 b : Nat) : Bool :=
  if b%2 = 0 then (pairedFlags input total effS0 (b/2)).1
  else (pairedFlags input total effS0 (b/2)).2

theorem screenFlags_eq (input : Nat → Nat) (total effS0 b : Nat) :
    screenFlags input total effS0 b = rawBlockFlag (registers effS0) effS0 total b input := by
  unfold screenFlags pairedFlags
  split
  · rename_i h
    have he : 2*(b/2) = b := by omega
    rw [he]
  · rename_i h
    have he : 2*(b/2)+1 = b := by omega
    rw [he]

def queue (input : Nat → Nat) (total core : Nat) (hasHalo : Bool) (effS0 : Nat) : List Nat :=
  buildQueue (screenFlags input total effS0) (totalBlocks total) (coreBlocks total core hasHalo)

/-- A partial block has no input loads in this half and contributes zero overflow. -/
def blockOverflow (input : Nat → Nat) (total effS0 b : Nat) : Bool :=
  if 1024*b+32*registers effS0 ≤ total then
    overflowCheck (shifted input (1024*b)) (32*registers effS0) else false

def screenOverflow (input : Nat → Nat) (total effS0 : Nat) : Bool :=
  (List.range ((totalBlocks total+1)/2)).any
    (fun warp => blockOverflow input total effS0 (2*warp) || blockOverflow input total effS0 (2*warp+1))

structure Summary where
  K : Nat
  unresolved : BitVec 32
  overflow : BitVec 32

def flagWord (b : Bool) : BitVec 32 := if b then 1#32 else 0#32

def join (x y : Summary) : Summary :=
  ⟨max x.K y.K, x.unresolved ||| y.unresolved, x.overflow ||| y.overflow⟩

def aggregate (result : Nat → Summary) : Summary → List Nat → Summary
  | init, [] => init
  | init, b::rest => aggregate result (join init (result b)) rest

def tileResult (input : Nat → Nat) (total maxSteps : Nat)
    (denseOther : Nat → Nat → Nat) (stale : Nat → Nat → Nat → Nat) (b : Nat) : TileSettlement :=
  pass2BResult (shifted input (1024*b)) (tileLength total b) maxSteps (denseOther b) (stale b)

def tileSummary (input : Nat → Nat) (total maxSteps : Nat)
    (denseOther : Nat → Nat → Nat) (stale : Nat → Nat → Nat → Nat) (b : Nat) : Summary :=
  let result := tileResult input total maxSteps denseOther stale b
  ⟨result.k_window, flagWord result.unresolved, flagWord result.overflow⟩

def initialSummary (input : Nat → Nat) (total core : Nat) (hasHalo : Bool) (effS0 : Nat)
    (order : List Nat) : Summary :=
  ⟨if order.length < coreBlocks total core hasHalo then max 1 (effS0+1) else 1,
   0#32, flagWord (screenOverflow input total effS0)⟩

/-- Exact fast-path host projection. order may be any atomic reservation permutation
of the computed queue; no exact-G claim is included in this projection. -/
def runPhase2 (input : Nat → Nat) (total core : Nat) (hasHalo : Bool)
    (effS0 maxSteps : Nat) (denseOther : Nat → Nat → Nat)
    (stale : Nat → Nat → Nat → Nat) (order : List Nat) : Summary :=
  if core = 0 then ⟨1, 0#32, 0#32⟩ else
    aggregate (tileSummary input total maxSteps denseOther stale)
      (initialSummary input total core hasHalo effS0 order) order

theorem supported_registers (effS0 : Nat) (he : effS0 = 256 ∨ effS0 = 384) :
    (registers effS0 = 40 ∨ registers effS0 = 44) ∧
      32*registers effS0 = 1024+effS0 := by
  rcases he with rfl | rfl <;> decide

theorem flagWord_zero (b : Bool) : flagWord b = 0#32 ↔ b = false := by
  cases b <;> decide

theorem join_right_comm (a b c : Summary) : join (join a b) c = join (join a c) b := by
  rcases a with ⟨aK, aU, aO⟩
  rcases b with ⟨bK, bU, bO⟩
  rcases c with ⟨cK, cU, cO⟩
  simp only [join]
  congr 1
  · omega
  · change (aU ||| bU) ||| cU = (aU ||| cU) ||| bU
    rw [BitVec.or_assoc, BitVec.or_comm bU cU, ← BitVec.or_assoc]
  · change (aO ||| bO) ||| cO = (aO ||| cO) ||| bO
    rw [BitVec.or_assoc, BitVec.or_comm bO cO, ← BitVec.or_assoc]

theorem aggregate_fold (result : Nat → Summary) (init : Summary) (order : List Nat) :
    aggregate result init order = order.foldl (fun acc b => join acc (result b)) init := by
  induction order generalizing init with
  | nil => rfl
  | cons b rest ih => simp only [aggregate, List.foldl, ih]

theorem aggregate_permutation (result : Nat → Summary) (init : Summary) (a b : List Nat)
    (hp : a.Perm b) : aggregate result init a = aggregate result init b := by
  rw [aggregate_fold, aggregate_fold]
  apply hp.foldl_eq'
  intro x _ y _ z
  exact join_right_comm z (result x) (result y)

theorem runPhase2_permutation (input : Nat → Nat) (total core : Nat) (hasHalo : Bool)
    (effS0 maxSteps : Nat) (denseOther : Nat → Nat → Nat)
    (stale : Nat → Nat → Nat → Nat) (a b : List Nat) (hp : a.Perm b) :
    runPhase2 input total core hasHalo effS0 maxSteps denseOther stale a =
      runPhase2 input total core hasHalo effS0 maxSteps denseOther stale b := by
  unfold runPhase2
  split
  · rfl
  · have hi : initialSummary input total core hasHalo effS0 a =
        initialSummary input total core hasHalo effS0 b := by
      simp only [initialSummary, hp.length_eq]
    rw [hi]
    exact aggregate_permutation _ _ a b hp

theorem aggregate_K_le (result : Nat → Summary) (init : Summary) (order : List Nat) (limit : Nat) :
    (aggregate result init order).K ≤ limit ↔
      init.K ≤ limit ∧ ∀ b, b ∈ order → (result b).K ≤ limit := by
  induction order generalizing init with
  | nil => simp [aggregate]
  | cons b rest ih => simp [aggregate, ih, join, Nat.max_le, and_assoc]

theorem aggregate_unresolved_zero (result : Nat → Summary) (init : Summary) (order : List Nat) :
    (aggregate result init order).unresolved = 0#32 ↔
      init.unresolved = 0#32 ∧ ∀ b, b ∈ order → (result b).unresolved = 0#32 := by
  induction order generalizing init with
  | nil => simp [aggregate]
  | cons b rest ih => simp [aggregate, ih, join, BitVec.or_eq_zero_iff, and_assoc]

theorem aggregate_overflow_zero (result : Nat → Summary) (init : Summary) (order : List Nat) :
    (aggregate result init order).overflow = 0#32 ↔
      init.overflow = 0#32 ∧ ∀ b, b ∈ order → (result b).overflow = 0#32 := by
  induction order generalizing init with
  | nil => simp [aggregate]
  | cons b rest ih => simp [aggregate, ih, join, BitVec.or_eq_zero_iff, and_assoc]

theorem coreBlocks_noHalo (total : Nat) : coreBlocks total total false = Gilbreath.FinalCoverage.finalBlocks total := by
  unfold coreBlocks Gilbreath.FinalCoverage.finalBlocks
  split <;> simp_all

theorem coreBlocks_le_total (total core : Nat) (halo : Bool) (hc : core ≤ total) :
    coreBlocks total core halo ≤ totalBlocks total := by
  unfold coreBlocks totalBlocks
  split
  · omega
  · cases halo <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · split <;> omega
    · omega

theorem coreBlocks_positive_core (total core : Nat) (halo : Bool) (b : Nat)
    (hb : b < coreBlocks total core halo) : 0 < core := by
  by_cases hz : core = 0
  · simp only [coreBlocks, hz, ↓reduceIte] at hb
    omega
  · omega

theorem tileLength_bound (total b : Nat) : tileLength total b ≤ 5376 := Nat.min_le_left _ _

theorem screenOverflow_false (input : Nat → Nat) (total effS0 : Nat)
    (ha : ∀ i, i < total → input i ≤ 2048) : screenOverflow input total effS0 = false := by
  have hb (b : Nat) : blockOverflow input total effS0 b = false := by
    unfold blockOverflow
    split
    · rename_i hfull
      apply (overflowCheck_false _ _).2
      intro i hi
      exact ha _ (by omega)
    · rfl
  simp only [screenOverflow, hb, Bool.false_or, List.any_eq_false]
  intro _ _ h
  contradiction

theorem queue_member (input : Nat → Nat) (total core : Nat) (halo : Bool) (effS0 b : Nat) :
    b ∈ queue input total core halo effS0 ↔
      b < coreBlocks total core halo ∧
        queueNeed (screenFlags input total effS0) (totalBlocks total) b = true :=
  mem_buildQueue _ _ _ _

theorem omitted_need_false (input : Nat → Nat) (total core : Nat) (halo : Bool) (effS0 : Nat)
    (order : List Nat) (hp : order.Perm (queue input total core halo effS0)) (b : Nat)
    (hb : b < coreBlocks total core halo) (hn : b ∉ order) :
    queueNeed (screenFlags input total effS0) (totalBlocks total) b = false := by
  cases he : queueNeed (screenFlags input total effS0) (totalBlocks total) b
  · rfl
  · have hm : b ∈ queue input total core halo effS0 := (queue_member _ _ _ _ _ _).2 ⟨hb, he⟩
    exact False.elim (hn (hp.mem_iff.mpr hm))

theorem omitted_reduces_count (input : Nat → Nat) (total core : Nat) (halo : Bool) (effS0 : Nat)
    (order : List Nat) (hp : order.Perm (queue input total core halo effS0)) (b : Nat)
    (hb : b < coreBlocks total core halo) (hn : b ∉ order) :
    order.length < coreBlocks total core halo := by
  have hneed := omitted_need_false input total core halo effS0 order hp b hb hn
  have he : (queue input total core halo effS0).length < (List.range (coreBlocks total core halo)).length := by
    apply List.length_filter_lt_length_iff_exists.mpr
    refine ⟨b, List.mem_range.mpr hb, ?_⟩
    rw [hneed]
    decide
  rw [List.length_range] at he
  rw [hp.length_eq]
  exact he

theorem aggregate_contains_init (result : Nat → Summary) (init : Summary) (order : List Nat) :
    init.K ≤ (aggregate result init order).K :=
  ((aggregate_K_le result init order _).1 (Nat.le_refl _)).1

theorem aggregate_contains_tile (result : Nat → Summary) (init : Summary) (order : List Nat) (b : Nat)
    (hb : b ∈ order) : (result b).K ≤ (aggregate result init order).K :=
  ((aggregate_K_le result init order _).1 (Nat.le_refl _)).2 b hb

theorem run_contains_tile (input : Nat → Nat) (total core : Nat) (halo : Bool)
    (effS0 maxSteps : Nat) (denseOther : Nat → Nat → Nat) (stale : Nat → Nat → Nat → Nat)
    (order : List Nat) (hp : order.Perm (queue input total core halo effS0)) (b : Nat)
    (hb : b ∈ order) :
    (tileResult input total maxSteps denseOther stale b).k_window ≤
      (runPhase2 input total core halo effS0 maxSteps denseOther stale order).K := by
  have hbm := (queue_member _ _ _ _ _ _).1 (hp.mem_iff.mp hb)
  have hc := coreBlocks_positive_core total core halo b hbm.1
  simp only [runPhase2, show core ≠ 0 by omega, ↓reduceIte]
  exact aggregate_contains_tile (tileSummary input total maxSteps denseOther stale)
    (initialSummary input total core halo effS0 order) order b hb

theorem run_tile_success (input : Nat → Nat) (total core : Nat) (halo : Bool)
    (effS0 maxSteps : Nat) (denseOther : Nat → Nat → Nat) (stale : Nat → Nat → Nat → Nat)
    (order : List Nat) (hp : order.Perm (queue input total core halo effS0))
    (hz : (runPhase2 input total core halo effS0 maxSteps denseOther stale order).unresolved = 0#32)
    (b : Nat) (hb : b ∈ order) : (tileResult input total maxSteps denseOther stale b).unresolved = false := by
  have hbm := (queue_member _ _ _ _ _ _).1 (hp.mem_iff.mp hb)
  have hc := coreBlocks_positive_core total core halo b hbm.1
  simp only [runPhase2, show core ≠ 0 by omega, ↓reduceIte] at hz
  have ht := ((aggregate_unresolved_zero _ _ _).1 hz).2 b hb
  exact (flagWord_zero _).1 ht

theorem omitted_screen_baseline (input : Nat → Nat) (total core : Nat) (halo : Bool)
    (effS0 maxSteps : Nat) (denseOther : Nat → Nat → Nat) (stale : Nat → Nat → Nat → Nat)
    (order : List Nat) (hp : order.Perm (queue input total core halo effS0)) (b : Nat)
    (hb : b < coreBlocks total core halo) (hn : b ∉ order) :
    effS0+1 ≤ (runPhase2 input total core halo effS0 maxSteps denseOther stale order).K := by
  have hc := coreBlocks_positive_core total core halo b hb
  have hcount := omitted_reduces_count input total core halo effS0 order hp b hb hn
  have hi := aggregate_contains_init (tileSummary input total maxSteps denseOther stale)
    (initialSummary input total core halo effS0 order) order
  change (if order.length < coreBlocks total core halo then max 1 (effS0+1) else 1) ≤ _ at hi
  rw [ite_eq_left hcount] at hi
  have hs : effS0+1 ≤ max 1 (effS0+1) := Nat.le_max_right _ _
  have hr : core ≠ 0 := by omega
  simpa only [runPhase2, hr, ↓reduceIte] using Nat.le_trans hs hi

theorem binary_lift_at (a : Nat → Nat) (length early later i : Nat)
    (hle : early ≤ later) (hi : i+later < length)
    (hb : BinaryOn (row a early) 0 (length-early)) : row a later i ≤ 1 := by
  have hp := binary_propagation (row a early) 0 (length-early) (later-early) hb
  have h := hp i (by omega) (by omega)
  rw [← row_add] at h
  have he : early+(later-early) = later := by omega
  rw [he] at h
  exact h

theorem queued_tile_covers (input : Nat → Nat) (total core : Nat) (halo : Bool)
    (effS0 maxSteps : Nat) (denseOther : Nat → Nat → Nat) (stale : Nat → Nat → Nat → Nat)
    (order : List Nat) (hp : order.Perm (queue input total core halo effS0))
    (hz : (runPhase2 input total core halo effS0 maxSteps denseOther stale order).unresolved = 0#32)
    (b i : Nat) (hb : b ∈ order) (hlo : 1024*b ≤ i)
    (hcone : i-1024*b + ((runPhase2 input total core halo effS0 maxSteps denseOther stale order).K-1) < tileLength total b) :
    row input ((runPhase2 input total core halo effS0 maxSteps denseOther stale order).K-1) i ≤ 1 := by
  have ht := run_tile_success input total core halo effS0 maxSteps denseOther stale order hp hz b hb
  have hK := run_contains_tile input total core halo effS0 maxSteps denseOther stale order hp b hb
  have hs := pass2BResult_success_sound (shifted input (1024*b)) (tileLength total b) maxSteps
    (denseOther b) (stale b) (tileResult input total maxSteps denseOther stale b).k_window
    (tileLength_bound total b) ht rfl
  have hlocal := binary_lift_at (shifted input (1024*b)) (tileLength total b)
    ((tileResult input total maxSteps denseOther stale b).k_window-1)
    ((runPhase2 input total core halo effS0 maxSteps denseOther stale order).K-1) (i-1024*b)
    (by omega) hcone hs.2.2.2
  change row (fun j => input (1024*b+j)) _ _ ≤ 1 at hlocal
  rw [row_shift] at hlocal
  have he : 1024*b+(i-1024*b) = i := by omega
  simpa only [he] using hlocal

theorem ordinary_cone (total b i k : Nat) (hlo : 1024*b ≤ i) (hhi : i < 1024*(b+1))
    (hk : k ≤ 4095) (hv : i+k < total) : i-1024*b+k < tileLength total b := by
  unfold tileLength
  apply Nat.lt_min.mpr
  constructor <;> omega

theorem skipped_tile_covers (input : Nat → Nat) (total core : Nat) (halo : Bool)
    (effS0 maxSteps : Nat) (denseOther : Nat → Nat → Nat) (stale : Nat → Nat → Nat → Nat)
    (order : List Nat) (hp : order.Perm (queue input total core halo effS0))
    (heff : effS0 = 256 ∨ effS0 = 384) (ha : ∀ i, i < total → input i ≤ 2048)
    (hmax : (runPhase2 input total core halo effS0 maxSteps denseOther stale order).K ≤ 4096)
    (b : Nat) (hb : b < coreBlocks total core halo) (hn : b ∉ order) :
    BinaryOn (row input ((runPhase2 input total core halo effS0 maxSteps denseOther stale order).K-1))
      (1024*b) 1024 := by
  have hr := supported_registers effS0 heff
  have hbase := omitted_screen_baseline input total core halo effS0 maxSteps denseOther stale order hp b hb hn
  have hq : effS0 ≤ (runPhase2 input total core halo effS0 maxSteps denseOther stale order).K-1 := by omega
  have hskip : b ∉ buildQueue (fun q => rawBlockFlag (registers effS0) effS0 total q input)
      (totalBlocks total) (coreBlocks total core halo) := by
    intro hm
    have hs : (fun q => rawBlockFlag (registers effS0) effS0 total q input) = screenFlags input total effS0 := by
      funext q; exact (screenFlags_eq input total effS0 q).symm
    rw [hs] at hm
    exact hn (hp.mem_iff.mpr hm)
  have hv := checked_raw_skipped_tile_binary (registers effS0) effS0 total (totalBlocks total)
    (coreBlocks total core halo) b
    ((runPhase2 input total core halo effS0 maxSteps denseOther stale order).K-1-effS0) input
    hr.1 (by omega) ((overflowCheck_false input total).2 ha) hb (by omega) hskip
  have ht : effS0+((runPhase2 input total core halo effS0 maxSteps denseOther stale order).K-1-effS0) =
      (runPhase2 input total core halo effS0 maxSteps denseOther stale order).K-1 := by omega
  simpa only [ht] using hv

theorem block_covers (input : Nat → Nat) (total core : Nat) (halo : Bool)
    (effS0 maxSteps : Nat) (denseOther : Nat → Nat → Nat) (stale : Nat → Nat → Nat → Nat)
    (order : List Nat) (hp : order.Perm (queue input total core halo effS0))
    (heff : effS0 = 256 ∨ effS0 = 384) (ha : ∀ i, i < total → input i ≤ 2048)
    (hz : (runPhase2 input total core halo effS0 maxSteps denseOther stale order).unresolved = 0#32)
    (hmax : (runPhase2 input total core halo effS0 maxSteps denseOther stale order).K ≤ 4096)
    (b i : Nat) (hb : b < coreBlocks total core halo) (hlo : 1024*b ≤ i) (hhi : i < 1024*(b+1))
    (hv : i+((runPhase2 input total core halo effS0 maxSteps denseOther stale order).K-1) < total) :
    row input ((runPhase2 input total core halo effS0 maxSteps denseOther stale order).K-1) i ≤ 1 := by
  by_cases hm : b ∈ order
  · exact queued_tile_covers input total core halo effS0 maxSteps denseOther stale order hp hz b i hm hlo
      (ordinary_cone total b i _ hlo hhi (by omega) hv)
  · exact skipped_tile_covers input total core halo effS0 maxSteps denseOther stale order hp heff ha hmax b hb hm
      i hlo (by omega)

theorem raw_inactive_full (input : Nat → Nat) (total effS0 b : Nat)
    (hf : rawBlockFlag (registers effS0) effS0 total b input = false) :
    1024*b+32*registers effS0 ≤ total := by
  by_cases hh : 1024*b+32*registers effS0 ≤ total
  · exact hh
  · simp only [rawBlockFlag, hh, ↓reduceIte] at hf
    contradiction

theorem inactive_block_binary (input : Nat → Nat) (total effS0 b : Nat)
    (heff : effS0 = 256 ∨ effS0 = 384) (ha : ∀ i, i < total → input i ≤ 2048)
    (hf : screenFlags input total effS0 b = false) :
    BinaryOn (row input effS0) (1024*b) 1024 := by
  rw [screenFlags_eq] at hf
  have hr := supported_registers effS0 heff
  have hfull := raw_inactive_full input total effS0 b hf
  have ho := (overflowCheck_false input total).2 ha
  have hb := paddedTile_bounded input total ho
  have hpad : rawBlockFlag (registers effS0) effS0 total b (paddedTile input total) = false := by
    rw [← rawBlockFlag_padding (registers effS0) effS0 total b input hr.1 (by omega)]
    exact hf
  have hbf : blockFlag (registers effS0) effS0 total b (paddedTile input total) = false := by
    rw [← rawBlockFlag_eq (registers effS0) effS0 total b (paddedTile input total) hr.1 (by omega) hb]
    exact hpad
  have hv := blockFlag_inactive_binary (registers effS0) effS0 total b (paddedTile input total)
    hr.1 (by omega) hb hbf
  intro i hlo hhi
  have hh := hv i hlo hhi
  rw [paddedTile_row input total effS0 i (by omega)] at hh
  exact hh

theorem omitted_full_screen (input : Nat → Nat) (total core : Nat) (halo : Bool) (effS0 : Nat)
    (order : List Nat) (hp : order.Perm (queue input total core halo effS0))
    (heff : effS0 = 256 ∨ effS0 = 384) (b : Nat)
    (hb : b < coreBlocks total core halo) (hn : b ∉ order) :
    1024*b+5120+effS0 ≤ total := by
  have hneed := omitted_need_false input total core halo effS0 order hp b hb hn
  have hf := (queueNeed_false _ _ _).1 hneed
  have hf4 := hf.2 4 (by omega)
  rw [screenFlags_eq] at hf4
  have hfull := raw_inactive_full input total effS0 (b+4) hf4
  have hr := supported_registers effS0 heff
  omega

theorem omitted_last_canSkip (input : Nat → Nat) (total effS0 : Nat)
    (order : List Nat) (hp : order.Perm (queue input total total false effS0))
    (ht : 0 < total) (heff : effS0 = 256 ∨ effS0 = 384)
    (hn : Gilbreath.FinalCoverage.finalBlocks total-1 ∉ order) :
    Gilbreath.FinalCoverage.CanSkipLast total effS0 := by
  have hpcount := Gilbreath.FinalCoverage.positive_blocks ht
  have hb : Gilbreath.FinalCoverage.finalBlocks total-1 < coreBlocks total total false := by
    rw [coreBlocks_noHalo]
    omega
  have hh := omitted_full_screen input total total false effS0 order hp heff _ hb hn
  exact hh

theorem last_384_queued (input : Nat → Nat) (total : Nat)
    (order : List Nat) (hp : order.Perm (queue input total total false 384)) (ht : 0 < total) :
    Gilbreath.FinalCoverage.finalBlocks total-1 ∈ order := by
  by_cases hm : Gilbreath.FinalCoverage.finalBlocks total-1 ∈ order
  · exact hm
  · have hs := omitted_last_canSkip input total 384 order hp ht (Or.inr rfl) hm
    exact False.elim (Gilbreath.FinalCoverage.final_384_must_queue ht hs)

theorem last_small_queued (input : Nat → Nat) (total effS0 : Nat)
    (order : List Nat) (hp : order.Perm (queue input total total false effS0))
    (ht : 0 < total) (hsmall : total ≤ 4352) (heff : effS0 = 256 ∨ effS0 = 384) :
    Gilbreath.FinalCoverage.finalBlocks total-1 ∈ order := by
  by_cases hm : Gilbreath.FinalCoverage.finalBlocks total-1 ∈ order
  · exact hm
  · have hs := omitted_last_canSkip input total effS0 order hp ht heff hm
    have he : 256 ≤ effS0 := by omega
    exact False.elim (Gilbreath.FinalCoverage.small_final_must_queue he hsmall hs)

theorem last_skipped_exact_256_edge (input : Nat → Nat) (total effS0 : Nat)
    (order : List Nat) (hp : order.Perm (queue input total total false effS0))
    (ht : 0 < total) (heff : effS0 = 256 ∨ effS0 = 384)
    (hn : Gilbreath.FinalCoverage.finalBlocks total-1 ∉ order) :
    effS0 = 256 ∧ ∃ q : Nat, 5 ≤ q ∧ total = 1024*q+256 := by
  have hs := omitted_last_canSkip input total effS0 order hp ht heff hn
  have he : effS0 = 256 := by
    rcases heff with he | he
    · exact he
    · subst effS0
      exact False.elim (Gilbreath.FinalCoverage.final_384_must_queue ht hs)
  refine ⟨he, ?_⟩
  subst effS0
  exact (Gilbreath.FinalCoverage.final_256_skip_iff ht).1 hs

theorem skipped_final_covers (input : Nat → Nat) (total effS0 maxSteps : Nat)
    (denseOther : Nat → Nat → Nat) (stale : Nat → Nat → Nat → Nat)
    (order : List Nat) (hp : order.Perm (queue input total total false effS0))
    (ht : 0 < total) (heff : effS0 = 256 ∨ effS0 = 384)
    (ha : ∀ i, i < total → input i ≤ 2048)
    (hn : Gilbreath.FinalCoverage.finalBlocks total-1 ∉ order) :
    BinaryOn (row input ((runPhase2 input total total false effS0 maxSteps denseOther stale order).K-1))
      (Gilbreath.FinalCoverage.lastStart total)
      (total-Gilbreath.FinalCoverage.lastStart total-
        ((runPhase2 input total total false effS0 maxSteps denseOther stale order).K-1)) := by
  have hcount := Gilbreath.FinalCoverage.positive_blocks ht
  have hb : Gilbreath.FinalCoverage.finalBlocks total-1 < coreBlocks total total false := by
    rw [coreBlocks_noHalo]
    omega
  have hneed := omitted_need_false input total total false effS0 order hp _ hb hn
  have hflags := (queueNeed_false _ _ _).1 hneed
  have hs := omitted_last_canSkip input total effS0 order hp ht heff hn
  have screens : ∀ d, d < 5 → BinaryOn (row input effS0)
      (Gilbreath.FinalCoverage.lastStart total+1024*d) 1024 := by
    intro d hd
    have hf := hflags.2 d (by omega)
    have hv := inactive_block_binary input total effS0 (Gilbreath.FinalCoverage.finalBlocks total-1+d) heff ha hf
    have he : 1024*(Gilbreath.FinalCoverage.finalBlocks total-1+d) =
        Gilbreath.FinalCoverage.lastStart total+1024*d := by
      unfold Gilbreath.FinalCoverage.lastStart
      omega
    simpa only [he] using hv
  have hbinary := Gilbreath.FinalCoverage.skipped_final_binary input ht heff hs screens
  have hbase := omitted_screen_baseline input total total false effS0 maxSteps denseOther stale order hp _ hb hn
  exact Gilbreath.FinalCoverage.final_suffix_lift input (by omega) hbinary

theorem queued_final_covers (input : Nat → Nat) (total effS0 maxSteps : Nat)
    (denseOther : Nat → Nat → Nat) (stale : Nat → Nat → Nat → Nat)
    (order : List Nat) (hp : order.Perm (queue input total total false effS0)) (ht : 0 < total)
    (hz : (runPhase2 input total total false effS0 maxSteps denseOther stale order).unresolved = 0#32)
    (hm : Gilbreath.FinalCoverage.finalBlocks total-1 ∈ order) :
    BinaryOn (row input ((runPhase2 input total total false effS0 maxSteps denseOther stale order).K-1))
      (Gilbreath.FinalCoverage.lastStart total)
      (total-Gilbreath.FinalCoverage.lastStart total-
        ((runPhase2 input total total false effS0 maxSteps denseOther stale order).K-1)) := by
  have hgeom := Gilbreath.FinalCoverage.last_input_covers_suffix ht
  let b := Gilbreath.FinalCoverage.finalBlocks total-1
  have hstart : 1024*b = Gilbreath.FinalCoverage.lastStart total := rfl
  have hlen : tileLength total b = total-Gilbreath.FinalCoverage.lastStart total := by
    unfold tileLength
    rw [hstart]
    exact Nat.min_eq_right (by omega)
  intro i hlo hhi
  apply queued_tile_covers input total total false effS0 maxSteps denseOther stale order hp hz b i hm
    (by rw [hstart]; exact hlo)
  rw [hstart, hlen]
  omega

theorem runPhase2_noHalo_sound (input : Nat → Nat) (total effS0 maxSteps : Nat)
    (denseOther : Nat → Nat → Nat) (stale : Nat → Nat → Nat → Nat)
    (order : List Nat) (hp : order.Perm (queue input total total false effS0))
    (heff : effS0 = 256 ∨ effS0 = 384) (ha : ∀ i, i < total → input i ≤ 2048)
    (hz : (runPhase2 input total total false effS0 maxSteps denseOther stale order).unresolved = 0#32)
    (_ho : (runPhase2 input total total false effS0 maxSteps denseOther stale order).overflow = 0#32)
    (_hpos : 1 ≤ (runPhase2 input total total false effS0 maxSteps denseOther stale order).K)
    (hmax : (runPhase2 input total total false effS0 maxSteps denseOther stale order).K ≤ 4096) :
    BinaryOn (row input ((runPhase2 input total total false effS0 maxSteps denseOther stale order).K-1))
      0 (total-((runPhase2 input total total false effS0 maxSteps denseOther stale order).K-1)) := by
  by_cases ht : 0 < total
  · apply Gilbreath.FinalCoverage.final_domain_covered input
    · intro b hb i hlo hhi hv
      apply block_covers input total total false effS0 maxSteps denseOther stale order hp heff ha hz hmax
        b i (by rw [coreBlocks_noHalo]; omega) hlo hhi hv
    · by_cases hm : Gilbreath.FinalCoverage.finalBlocks total-1 ∈ order
      · exact queued_final_covers input total effS0 maxSteps denseOther stale order hp ht hz hm
      · exact skipped_final_covers input total effS0 maxSteps denseOther stale order hp ht heff ha hm
  · intro i _ hi
    omega

theorem runPhase2_halo_sound (input : Nat → Nat) (total core effS0 maxSteps : Nat)
    (denseOther : Nat → Nat → Nat) (stale : Nat → Nat → Nat → Nat)
    (order : List Nat) (hp : order.Perm (queue input total core true effS0))
    (heff : effS0 = 256 ∨ effS0 = 384) (ha : ∀ i, i < total → input i ≤ 2048)
    (_hc : core ≤ total)
    (hz : (runPhase2 input total core true effS0 maxSteps denseOther stale order).unresolved = 0#32)
    (_ho : (runPhase2 input total core true effS0 maxSteps denseOther stale order).overflow = 0#32)
    (_hpos : 1 ≤ (runPhase2 input total core true effS0 maxSteps denseOther stale order).K)
    (hmax : (runPhase2 input total core true effS0 maxSteps denseOther stale order).K ≤ 4096) :
    BinaryOn (row input ((runPhase2 input total core true effS0 maxSteps denseOther stale order).K-1))
      0 (min core (total-((runPhase2 input total core true effS0 maxSteps denseOther stale order).K-1))) := by
  intro i _ hi
  simp only [Nat.zero_add] at hi
  have hic : i < core := Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _)
  have hiv : i < total-((runPhase2 input total core true effS0 maxSteps denseOther stale order).K-1) :=
    Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _)
  have hb : i/1024 < coreBlocks total core true := by
    unfold coreBlocks
    simp only [show core ≠ 0 by omega, ↓reduceIte]
    omega
  exact block_covers input total core true effS0 maxSteps denseOther stale order hp heff ha hz hmax
    (i/1024) i hb (by omega) (by omega) (by omega)

/-- Coverage of all valid core entries with a halo, and the ENTIRE final shrinking
row without one. Queue membership, last-block forcing and the exceptional skipped
256-step tail are all derived from the actual computed flags. -/
def certifiedLength (total core : Nat) (hasHalo : Bool) (K : Nat) : Nat :=
  if hasHalo then min core (total-(K-1)) else total-(K-1)

theorem runPhase2_sound (input : Nat → Nat) (total core : Nat) (hasHalo : Bool)
    (effS0 maxSteps : Nat) (denseOther : Nat → Nat → Nat) (stale : Nat → Nat → Nat → Nat)
    (order : List Nat) (hp : order.Perm (queue input total core hasHalo effS0))
    (heff : effS0 = 256 ∨ effS0 = 384) (ha : ∀ i, i < total → input i ≤ 2048)
    (hc : core ≤ total) (hfinal : hasHalo = false → core = total)
    (hz : (runPhase2 input total core hasHalo effS0 maxSteps denseOther stale order).unresolved = 0#32)
    (ho : (runPhase2 input total core hasHalo effS0 maxSteps denseOther stale order).overflow = 0#32)
    (hpos : 1 ≤ (runPhase2 input total core hasHalo effS0 maxSteps denseOther stale order).K)
    (hmax : (runPhase2 input total core hasHalo effS0 maxSteps denseOther stale order).K ≤ 4096) :
    BinaryOn (row input ((runPhase2 input total core hasHalo effS0 maxSteps denseOther stale order).K-1))
      0 (certifiedLength total core hasHalo
        (runPhase2 input total core hasHalo effS0 maxSteps denseOther stale order).K) := by
  cases hasHalo
  · have he := hfinal rfl
    subst core
    exact runPhase2_noHalo_sound input total effS0 maxSteps denseOther stale order hp heff ha hz ho hpos hmax
  · exact runPhase2_halo_sound input total core effS0 maxSteps denseOther stale order hp heff ha hc hz ho hpos hmax

theorem runPhase2_halo_full_core (input : Nat → Nat) (total core effS0 maxSteps : Nat)
    (denseOther : Nat → Nat → Nat) (stale : Nat → Nat → Nat → Nat)
    (order : List Nat) (hp : order.Perm (queue input total core true effS0))
    (heff : effS0 = 256 ∨ effS0 = 384) (ha : ∀ i, i < total → input i ≤ 2048) (hc : core ≤ total)
    (hz : (runPhase2 input total core true effS0 maxSteps denseOther stale order).unresolved = 0#32)
    (ho : (runPhase2 input total core true effS0 maxSteps denseOther stale order).overflow = 0#32)
    (hpos : 1 ≤ (runPhase2 input total core true effS0 maxSteps denseOther stale order).K)
    (hmax : (runPhase2 input total core true effS0 maxSteps denseOther stale order).K ≤ 4096)
    (hhalo : core+((runPhase2 input total core true effS0 maxSteps denseOther stale order).K-1) ≤ total) :
    BinaryOn (row input ((runPhase2 input total core true effS0 maxSteps denseOther stale order).K-1)) 0 core := by
  have h := runPhase2_halo_sound input total core effS0 maxSteps denseOther stale order hp heff ha hc hz ho hpos hmax
  have he : min core (total-((runPhase2 input total core true effS0 maxSteps denseOther stale order).K-1)) = core := by
    apply Nat.min_eq_left
    omega
  simpa only [he] using h

/-- Source zero-filled component when its block lacks a complete input window. -/
def loadedInput (input : Nat → Nat) (total effS0 b j : Nat) : Int :=
  if 1024*b+32*registers effS0 ≤ total then
    Int.ofNat (paddedTile input total (1024*b+j)) else 0

/-- One actual paired screen: a common packed register program is tested at bit14
and bit30, with forced-active flags for either incomplete input component. -/
def pairedProgram (input : Nat → Nat) (total effS0 warp : Nat) : Bool × Bool :=
  let regs := registers effS0
  let lo := 2*warp
  let hi := lo+1
  let words := registerRaw regs effS0 (loadedInput input total effS0 lo) (loadedInput input total effS0 hi)
  (if 1024*lo+32*regs ≤ total then screenFlag regs words 14 else true,
   if 1024*hi+32*regs ≤ total then screenFlag regs words 30 else true)

theorem loadedInput_bounded (input : Nat → Nat) (total effS0 b : Nat)
    (ha : ∀ i, i < total → input i ≤ 2048) :
    ∀ j, (loadedInput input total effS0 b j).natAbs ≤ 2048 := by
  intro j
  unfold loadedInput
  split
  · exact paddedTile_bounded input total ((overflowCheck_false input total).2 ha) _
  · decide

theorem pairedFlags_execution (input : Nat → Nat) (total effS0 warp : Nat)
    (heff : effS0 = 256 ∨ effS0 = 384) (ha : ∀ i, i < total → input i ≤ 2048) :
    pairedFlags input total effS0 warp = pairedProgram input total effS0 warp := by
  have hr := supported_registers effS0 heff
  have hb := paddedTile_bounded input total ((overflowCheck_false input total).2 ha)
  have hf (b : Nat) : rawBlockFlag (registers effS0) effS0 total b input =
      blockFlag (registers effS0) effS0 total b (paddedTile input total) := by
    rw [rawBlockFlag_padding (registers effS0) effS0 total b input hr.1 (by omega)]
    exact rawBlockFlag_eq (registers effS0) effS0 total b (paddedTile input total) hr.1 (by omega) hb
  unfold pairedFlags pairedProgram
  dsimp only
  apply Prod.ext
  · dsimp only
    rw [hf]
    unfold blockFlag
    by_cases hh : 1024*(2*warp)+32*registers effS0 ≤ total
    · rw [ite_eq_left hh, ite_eq_left hh]
      rw [paired_screen_low (registers effS0) effS0
        (loadedInput input total effS0 (2*warp)) (loadedInput input total effS0 (2*warp+1)) hr.1]
      have he : loadedInput input total effS0 (2*warp) =
          (fun j => Int.ofNat (paddedTile input total (1024*(2*warp)+j))) := by
        funext j
        simp only [loadedInput, hh, ↓reduceIte]
      rw [he]
    · simp only [hh, ↓reduceIte]
  · dsimp only
    rw [hf]
    unfold blockFlag
    by_cases hh : 1024*(2*warp+1)+32*registers effS0 ≤ total
    · rw [ite_eq_left hh, ite_eq_left hh]
      rw [paired_screen_high (registers effS0) effS0
        (loadedInput input total effS0 (2*warp)) (loadedInput input total effS0 (2*warp+1)) hr.1]
      have he : loadedInput input total effS0 (2*warp+1) =
          (fun j => Int.ofNat (paddedTile input total (1024*(2*warp+1)+j))) := by
        funext j
        simp only [loadedInput, hh, ↓reduceIte]
      rw [he]
    · simp only [hh, ↓reduceIte]

theorem warp_load_split (effS0 i : Nat) (heff : effS0 = 256 ∨ effS0 = 384)
    (hi : i < 32*registers effS0) :
    i/registers effS0 < 32 ∧ i%registers effS0 < registers effS0 ∧
      (i/registers effS0)*registers effS0+i%registers effS0 = i := by
  have hr := supported_registers effS0 heff
  have hp : 0 < registers effS0 := by omega
  exact ⟨(Nat.div_lt_iff_lt_mul hp).2 hi, Nat.mod_lt _ hp, Gilbreath.Phase2.register_index_inverse _ _ hp⟩

theorem queued_tile_covers_at (input : Nat → Nat) (total core : Nat) (halo : Bool)
    (effS0 maxSteps : Nat) (denseOther : Nat → Nat → Nat) (stale : Nat → Nat → Nat → Nat)
    (order : List Nat) (hp : order.Perm (queue input total core halo effS0))
    (hz : (runPhase2 input total core halo effS0 maxSteps denseOther stale order).unresolved = 0#32)
    (K : Nat) (hlarge : (runPhase2 input total core halo effS0 maxSteps denseOther stale order).K ≤ K)
    (b i : Nat) (hb : b ∈ order) (hlo : 1024*b ≤ i)
    (hcone : i-1024*b + (K-1) < tileLength total b) :
    row input (K-1) i ≤ 1 := by
  have ht := run_tile_success input total core halo effS0 maxSteps denseOther stale order hp hz b hb
  have hK := run_contains_tile input total core halo effS0 maxSteps denseOther stale order hp b hb
  have hs := pass2BResult_success_sound (shifted input (1024*b)) (tileLength total b) maxSteps
    (denseOther b) (stale b) (tileResult input total maxSteps denseOther stale b).k_window
    (tileLength_bound total b) ht rfl
  have hlocal := binary_lift_at (shifted input (1024*b)) (tileLength total b)
    ((tileResult input total maxSteps denseOther stale b).k_window-1)
    (K-1) (i-1024*b)
    (by omega) hcone hs.2.2.2
  change row (fun j => input (1024*b+j)) _ _ ≤ 1 at hlocal
  rw [row_shift] at hlocal
  have he : 1024*b+(i-1024*b) = i := by omega
  simpa only [he] using hlocal

theorem skipped_tile_covers_at (input : Nat → Nat) (total core : Nat) (halo : Bool)
    (effS0 maxSteps : Nat) (denseOther : Nat → Nat → Nat) (stale : Nat → Nat → Nat → Nat)
    (order : List Nat) (hp : order.Perm (queue input total core halo effS0))
    (heff : effS0 = 256 ∨ effS0 = 384) (ha : ∀ i, i < total → input i ≤ 2048)
    (K : Nat) (hlarge : (runPhase2 input total core halo effS0 maxSteps denseOther stale order).K ≤ K)
    (hmax : K ≤ 4096)
    (b : Nat) (hb : b < coreBlocks total core halo) (hn : b ∉ order) :
    BinaryOn (row input (K-1))
      (1024*b) 1024 := by
  have hr := supported_registers effS0 heff
  have hbase := omitted_screen_baseline input total core halo effS0 maxSteps denseOther stale order hp b hb hn
  have hq : effS0 ≤ K-1 := by omega
  have hskip : b ∉ buildQueue (fun q => rawBlockFlag (registers effS0) effS0 total q input)
      (totalBlocks total) (coreBlocks total core halo) := by
    intro hm
    have hs : (fun q => rawBlockFlag (registers effS0) effS0 total q input) = screenFlags input total effS0 := by
      funext q; exact (screenFlags_eq input total effS0 q).symm
    rw [hs] at hm
    exact hn (hp.mem_iff.mpr hm)
  have hv := checked_raw_skipped_tile_binary (registers effS0) effS0 total (totalBlocks total)
    (coreBlocks total core halo) b
    (K-1-effS0) input
    hr.1 (by omega) ((overflowCheck_false input total).2 ha) hb (by omega) hskip
  have ht : effS0+(K-1-effS0) =
      K-1 := by omega
  simpa only [ht] using hv

theorem block_covers_at (input : Nat → Nat) (total core : Nat) (halo : Bool)
    (effS0 maxSteps : Nat) (denseOther : Nat → Nat → Nat) (stale : Nat → Nat → Nat → Nat)
    (order : List Nat) (hp : order.Perm (queue input total core halo effS0))
    (heff : effS0 = 256 ∨ effS0 = 384) (ha : ∀ i, i < total → input i ≤ 2048)
    (hz : (runPhase2 input total core halo effS0 maxSteps denseOther stale order).unresolved = 0#32)
    (K : Nat) (hlarge : (runPhase2 input total core halo effS0 maxSteps denseOther stale order).K ≤ K)
    (hmax : K ≤ 4096)
    (b i : Nat) (hb : b < coreBlocks total core halo) (hlo : 1024*b ≤ i) (hhi : i < 1024*(b+1))
    (hv : i+(K-1) < total) :
    row input (K-1) i ≤ 1 := by
  by_cases hm : b ∈ order
  · exact queued_tile_covers_at input total core halo effS0 maxSteps denseOther stale order hp hz K hlarge b i hm hlo
      (ordinary_cone total b i _ hlo hhi (by omega) hv)
  · exact skipped_tile_covers_at input total core halo effS0 maxSteps denseOther stale order hp heff ha K hlarge hmax b hb hm
      i hlo (by omega)

theorem runPhase2_positive (input : Nat → Nat) (total core : Nat) (halo : Bool)
    (effS0 maxSteps : Nat) (denseOther : Nat → Nat → Nat) (stale : Nat → Nat → Nat → Nat)
    (order : List Nat) : 1 ≤ (runPhase2 input total core halo effS0 maxSteps denseOther stale order).K := by
  unfold runPhase2
  split
  · decide
  · have h := aggregate_contains_init (tileSummary input total maxSteps denseOther stale)
      (initialSummary input total core halo effS0 order) order
    have hi : 1 ≤ (initialSummary input total core halo effS0 order).K := by
      unfold initialSummary
      split
      · exact Nat.le_max_left _ _
      · exact Nat.le_refl _
    exact Nat.le_trans hi h

/-- Without a halo, the already proved whole shrinking row can be propagated.
This uses the complete final-suffix proof, not merely a core-prefix certificate. -/
theorem runPhase2_noHalo_sound_at (input : Nat → Nat) (total effS0 maxSteps : Nat)
    (denseOther : Nat → Nat → Nat) (stale : Nat → Nat → Nat → Nat)
    (order : List Nat) (hp : order.Perm (queue input total total false effS0))
    (heff : effS0 = 256 ∨ effS0 = 384) (ha : ∀ i, i < total → input i ≤ 2048)
    (hz : (runPhase2 input total total false effS0 maxSteps denseOther stale order).unresolved = 0#32)
    (ho : (runPhase2 input total total false effS0 maxSteps denseOther stale order).overflow = 0#32)
    (K : Nat) (hlarge : (runPhase2 input total total false effS0 maxSteps denseOther stale order).K ≤ K)
    (hmax : K ≤ 4096) : BinaryOn (row input (K-1)) 0 (total-(K-1)) := by
  have hb := runPhase2_noHalo_sound input total effS0 maxSteps denseOther stale order hp heff ha hz ho
    (runPhase2_positive input total total false effS0 maxSteps denseOther stale order) (by omega)
  intro i _ hi
  exact binary_lift_at input total
    ((runPhase2 input total total false effS0 maxSteps denseOther stale order).K-1) (K-1) i
    (by omega) (by omega) hb

/-- With a halo, target K is applied DIRECTLY to retained5376-input tile cones
and five-screen skip cones. No propagation of a bare core-only certificate occurs. -/
theorem runPhase2_halo_sound_at (input : Nat → Nat) (total core effS0 maxSteps : Nat)
    (denseOther : Nat → Nat → Nat) (stale : Nat → Nat → Nat → Nat)
    (order : List Nat) (hp : order.Perm (queue input total core true effS0))
    (heff : effS0 = 256 ∨ effS0 = 384) (ha : ∀ i, i < total → input i ≤ 2048)
    (_hc : core ≤ total)
    (hz : (runPhase2 input total core true effS0 maxSteps denseOther stale order).unresolved = 0#32)
    (_ho : (runPhase2 input total core true effS0 maxSteps denseOther stale order).overflow = 0#32)
    (K : Nat) (hlarge : (runPhase2 input total core true effS0 maxSteps denseOther stale order).K ≤ K)
    (hmax : K ≤ 4096) : BinaryOn (row input (K-1)) 0 (min core (total-(K-1))) := by
  intro i _ hi
  simp only [Nat.zero_add] at hi
  have hic : i < core := Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _)
  have hiv : i < total-(K-1) := Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _)
  have hb : i/1024 < coreBlocks total core true := by
    unfold coreBlocks
    simp only [show core ≠ 0 by omega, ↓reduceIte]
    omega
  exact block_covers_at input total core true effS0 maxSteps denseOther stale order hp heff ha hz K hlarge hmax
    (i/1024) i hb (by omega) (by omega) (by omega)

/-- Whole-supersegment soundness at ANY final horizon K at least the computed
local K and at most4096. Halo lookahead is retained in the direct tile proof. -/
theorem runPhase2_sound_at (input : Nat → Nat) (total core : Nat) (hasHalo : Bool)
    (effS0 maxSteps : Nat) (denseOther : Nat → Nat → Nat) (stale : Nat → Nat → Nat → Nat)
    (order : List Nat) (hp : order.Perm (queue input total core hasHalo effS0))
    (heff : effS0 = 256 ∨ effS0 = 384) (ha : ∀ i, i < total → input i ≤ 2048)
    (hc : core ≤ total) (hfinal : hasHalo = false → core = total)
    (hz : (runPhase2 input total core hasHalo effS0 maxSteps denseOther stale order).unresolved = 0#32)
    (ho : (runPhase2 input total core hasHalo effS0 maxSteps denseOther stale order).overflow = 0#32)
    (K : Nat) (hlarge : (runPhase2 input total core hasHalo effS0 maxSteps denseOther stale order).K ≤ K)
    (hmax : K ≤ 4096) : BinaryOn (row input (K-1)) 0 (certifiedLength total core hasHalo K) := by
  cases hasHalo
  · have he := hfinal rfl
    subst core
    exact runPhase2_noHalo_sound_at input total effS0 maxSteps denseOther stale order hp heff ha hz ho K hlarge hmax
  · exact runPhase2_halo_sound_at input total core effS0 maxSteps denseOther stale order hp heff ha hc hz ho K hlarge hmax

theorem runPhase2_halo_full_core_at (input : Nat → Nat) (total core effS0 maxSteps : Nat)
    (denseOther : Nat → Nat → Nat) (stale : Nat → Nat → Nat → Nat)
    (order : List Nat) (hp : order.Perm (queue input total core true effS0))
    (heff : effS0 = 256 ∨ effS0 = 384) (ha : ∀ i, i < total → input i ≤ 2048) (hc : core ≤ total)
    (hz : (runPhase2 input total core true effS0 maxSteps denseOther stale order).unresolved = 0#32)
    (ho : (runPhase2 input total core true effS0 maxSteps denseOther stale order).overflow = 0#32)
    (K : Nat) (hlarge : (runPhase2 input total core true effS0 maxSteps denseOther stale order).K ≤ K)
    (hmax : K ≤ 4096) (hhalo : core+(K-1) ≤ total) : BinaryOn (row input (K-1)) 0 core := by
  have h := runPhase2_halo_sound_at input total core effS0 maxSteps denseOther stale order hp heff ha hc hz ho K hlarge hmax
  have he : min core (total-(K-1)) = core := Nat.min_eq_left (by omega)
  simpa only [he] using h

theorem queue_length_le (input : Nat → Nat) (total core : Nat) (halo : Bool) (effS0 : Nat) :
    (queue input total core halo effS0).length ≤ coreBlocks total core halo := by
  have h := List.length_filter_le (queueNeed (screenFlags input total effS0) (totalBlocks total))
    (List.range (coreBlocks total core halo))
  simpa only [queue, buildQueue, List.length_range] using h

/-- Supported supersegment sizes make all source32-bit queue/block counts and
64-bit input-base arithmetic nonwrapping. These bounds do not model wrap as Nat. -/
theorem host_geometry_no_wrap (input : Nat → Nat) (total core : Nat) (halo : Bool) (effS0 : Nat)
    (ht : total ≤ 2^32) (hc : core ≤ total) :
    totalBlocks total ≤ 2^22 ∧ coreBlocks total core halo ≤ 2^22 ∧
      (queue input total core halo effS0).length ≤ 2^22 ∧ total+1023 < 2^64 ∧
      ∀ b, b < coreBlocks total core halo → 1024*b+5376 < 2^64 := by
  have hb : totalBlocks total ≤ 2^22 := by unfold totalBlocks; omega
  have hcore := coreBlocks_le_total total core halo hc
  have hqueue := queue_length_le input total core halo effS0
  refine ⟨hb, by omega, by omega, by omega, ?_⟩
  intro b hbi
  omega

theorem order_length_no_wrap (input : Nat → Nat) (total core : Nat) (halo : Bool) (effS0 : Nat)
    (order : List Nat) (hp : order.Perm (queue input total core halo effS0))
    (ht : total ≤ 2^32) (hc : core ≤ total) : order.length < 2^32 := by
  have hh := (host_geometry_no_wrap input total core halo effS0 ht hc).2.2.1
  rw [hp.length_eq]
  omega

theorem full_input_is_total_block (total effS0 b : Nat) (heff : effS0 = 256 ∨ effS0 = 384)
    (hfull : 1024*b+32*registers effS0 ≤ total) : b < totalBlocks total := by
  have hr := supported_registers effS0 heff
  unfold totalBlocks
  omega

theorem active_warp_index (total warp : Nat) :
    2*warp < totalBlocks total ↔ warp < (totalBlocks total+1)/2 := by omega

theorem queue_flag_read_bounds (input : Nat → Nat) (total effS0 b : Nat)
    (h : queueNeed (screenFlags input total effS0) (totalBlocks total) b = false) :
    ∀ d, d ≤ 4 → b+d < totalBlocks total := by
  have hh := (queueNeed_false _ _ _).1 h
  intro d hd
  omega

end Gilbreath.Phase2Host
