import Gilbreath.Phase2Pass2A
import Gilbreath.Phase2Sparse

set_option maxRecDepth 10000

namespace Gilbreath.Phase2Execution
open Gilbreath.Binary16

def signedDiff (x y : Int) : Int := Int.ofNat x.natAbs - Int.ofNat y.natAbs

/-- Source int subtraction followed by the conditional negation/uint16 store. -/
def denseValue (a b : Nat) : Nat :=
  let d : Int := (a : Int) - (b : Int)
  if d < 0 then (-d).toNat else d.toNat

theorem denseValue_eq (a b : Nat) : denseValue a b = absDiff a b := by
  unfold denseValue absDiff
  dsimp only
  split
  · rename_i h
    have ht := Int.toNat_of_nonneg (show 0 ≤ -((a : Int)-(b : Int)) by omega)
    omega
  · rename_i h
    have ht := Int.toNat_of_nonneg (show 0 ≤ (a : Int)-(b : Int) by omega)
    omega

/-- Increasing-j assignments within one lane, retaining the updated array. -/
def innerWrites (old : Nat → Int) : Nat → Nat → Int
  | 0, j => old j
  | k+1, j =>
      if j = k then signedDiff (innerWrites old k k) (innerWrites old k (k+1))
      else innerWrites old k j

theorem innerWrites_spec (old : Nat → Int) (k j : Nat) :
    innerWrites old k j = if j < k then signedDiff (old j) (old (j+1)) else old j := by
  induction k generalizing j with
  | zero => simp [innerWrites]
  | succ k ih =>
    simp only [innerWrites, ih]
    by_cases h : j = k
    · subst j; simp [show ¬ k+1 < k by omega]
    · have he : (j < k+1) = (j < k) := propext (by omega)
      simp [h, he]

/-- __shfl_down_sync captures old r[0] before any assignment. At lane31,
out-of-range shuffle returns the caller's own r[0]. -/
def capturedNext (regs : Nat) (r : Nat → Int) (lane : Nat) : Int :=
  if lane+1 < 32 then r ((lane+1)*regs) else r (lane*regs)

/-- One source sweep: capture, increasing-j writes, final-register assignment. -/
def registerSweep (regs : Nat) (r : Nat → Int) (i : Nat) : Int :=
  let lane := i/regs
  let j := i%regs
  let old := fun k => r (lane*regs+k)
  let capture := capturedNext regs r lane
  let updated := innerWrites old (regs-1)
  if j = regs-1 then signedDiff (updated j) capture else updated j

def registerRun (regs : Nat) : Nat → (Nat → Int) → Nat → Int
  | 0, input => input
  | s+1, input => registerSweep regs (registerRun regs s input)

theorem captured_lane31 (regs : Nat) (r : Nat → Int) :
    capturedNext regs r 31 = r (31*regs) := by simp [capturedNext]

theorem registerSweep_interior (regs : Nat) (r : Nat → Int) (i : Nat)
    (hi : i+1 < 32*regs) :
    registerSweep regs r i = signedDiff (r i) (r (i+1)) := by
  have hr : 0 < regs := by omega
  have hmod : i%regs < regs := Nat.mod_lt _ hr
  have hind := Gilbreath.Phase2.register_index_inverse regs i hr
  unfold registerSweep
  simp only [innerWrites_spec]
  by_cases hj : i%regs = regs-1
  · simp only [hj, Nat.lt_irrefl, ↓reduceIte]
    have hn : (i/regs+1)*regs = i+1 := by rw [Nat.add_mul]; omega
    have hl : i/regs+1 < 32 := by
      apply (Nat.mul_lt_mul_right hr).mp
      rw [hn]
      exact hi
    simp only [capturedNext, hl, ↓reduceIte, hn]
    congr 1
    congr 1
    omega
  · have hj' : i%regs < regs-1 := by omega
    simp only [hj, hj', ↓reduceIte]
    rw [hind]
    congr 1
    congr 1
    omega

/-- The requested source-register output theorem, derived from the sequential writes. -/
theorem registerRun_exact (regs s : Nat) (input : Nat → Int) (i : Nat)
    (hi : i+s < 32*regs) :
    (registerRun regs s input i).natAbs = row (fun j => (input j).natAbs) s i := by
  induction s generalizing i with
  | zero => rfl
  | succ s ih =>
    change (registerSweep regs (registerRun regs s input) i).natAbs = _
    rw [registerSweep_interior regs _ i (by omega)]
    unfold signedDiff
    calc
      _ = absDiff (registerRun regs s input i).natAbs
          (registerRun regs s input (i+1)).natAbs := natAbs_sub_nat _ _
      _ = _ := by rw [ih i (by omega), ih (i+1) (by omega)]; rfl

/-- Low/high half2 components undergo independent identical register programs. -/
def half2Sweep (regs : Nat) (r : Nat → Int × Int) (i : Nat) : Int × Int :=
  (registerSweep regs (fun j => (r j).1) i,
   registerSweep regs (fun j => (r j).2) i)

def half2Run (regs : Nat) : Nat → (Nat → Int × Int) → Nat → Int × Int
  | 0, input => input
  | s+1, input => half2Sweep regs (half2Run regs s input)

theorem half2Run_components (regs s : Nat) (input : Nat → Int × Int) :
    half2Run regs s input = fun i =>
      (registerRun regs s (fun j => (input j).1) i,
       registerRun regs s (fun j => (input j).2) i) := by
  induction s with
  | zero => rfl
  | succ s ih => rw [half2Run, ih]; rfl

def encodeSigned (z : Int) : Nat := encode (decide (z < 0)) z.natAbs

def packedHalf2 (lo hi : Int) : BitVec 32 :=
  (BitVec.ofNat 16 (encodeSigned hi)) ++ (BitVec.ofNat 16 (encodeSigned lo))

theorem packedHalf2_low (lo hi : Int) :
    (packedHalf2 lo hi).getLsbD 14 = bit14 (encodeSigned lo) := by
  simp only [packedHalf2, BitVec.getLsbD_append, show 14 < 16 by decide, ↓reduceIte]
  simp only [BitVec.getLsbD_ofNat]
  simp only [Nat.testBit_eq_decide_div_mod_eq, bit14]
  change decide (_ / 16384 % 2 = 1) = (_ / 16384 % 2 == 1)
  by_cases h : encodeSigned lo / 16384 % 2 = 1 <;> simp [h]

theorem packedHalf2_high (lo hi : Int) :
    (packedHalf2 lo hi).getLsbD 30 = bit14 (encodeSigned hi) := by
  simp only [packedHalf2, BitVec.getLsbD_append, show ¬ 30 < 16 by decide, ↓reduceIte]
  change (BitVec.ofNat 16 (encodeSigned hi)).getLsbD 14 = _
  simp only [BitVec.getLsbD_ofNat]
  simp only [Nat.testBit_eq_decide_div_mod_eq, bit14]
  change decide (_ / 16384 % 2 = 1) = (_ / 16384 % 2 == 1)
  by_cases h : encodeSigned hi / 16384 % 2 = 1 <;> simp [h]

theorem encodeSigned_screen (z : Int) (hz : z.natAbs ≤ 2048) :
    bit14 (encodeSigned z) = true ↔ 2 ≤ z.natAbs :=
  bit14_iff _ _ hz

/-- Increasing-index bitwise OR assignments, including the initial zero accumulator. -/
def orRegisters (n : Nat) (raw : Nat → BitVec 32) : BitVec 32 :=
  match n with
  | 0 => 0#32
  | k+1 => orRegisters k raw ||| raw k

theorem orRegisters_false (n : Nat) (raw : Nat → BitVec 32) (bit : Nat) :
    (orRegisters n raw).getLsbD bit = false ↔
      ∀ j, j < n → (raw j).getLsbD bit = false := by
  induction n with
  | zero => simp [orRegisters]
  | succ n ih =>
    simp only [orRegisters, BitVec.getLsbD_or, Bool.or_eq_false_iff, ih]
    constructor
    · intro h j hj
      by_cases he : j = n
      · simpa [he] using h.2
      · exact h.1 j (by omega)
    · intro h
      exact ⟨fun j hj => h j (by omega), h n (by omega)⟩

/-- Exactly the source full_lanes/rem_j split, including the partially checked lane. -/
def validCount (regs lane : Nat) : Nat :=
  if lane < 1024/regs then regs else
  if 1024%regs > 0 ∧ lane = 1024/regs then 1024%regs else 0

theorem validCount_exact (regs lane j : Nat) (hr : regs = 40 ∨ regs = 44) :
    j < validCount regs lane ↔ j < regs ∧ lane*regs+j < 1024 := by
  rcases hr with hr | hr <;> subst regs <;>
    simp [validCount] <;> split <;> simp_all <;>
      first | omega | (split <;> simp_all <;> omega)

theorem validCount44 : validCount 44 22 = 44 ∧ validCount 44 23 = 12 ∧
    validCount 44 24 = 0 := by decide

theorem validCount40 : validCount 40 24 = 40 ∧ validCount 40 25 = 24 ∧
    validCount 40 26 = 0 := by decide

/-- Source or_valid followed by a warp-wide any on one of bits14/30. -/
def screenFlag (regs : Nat) (raw : Nat → BitVec 32) (bit : Nat) : Bool :=
  (orRegisters 32 (fun lane => orRegisters (validCount regs lane)
    (fun j => raw (lane*regs+j)))).getLsbD bit

theorem screenFlag_false (regs : Nat) (raw : Nat → BitVec 32) (bit : Nat)
    (hr : regs = 40 ∨ regs = 44) :
    screenFlag regs raw bit = false ↔
      ∀ i, i < 1024 → (raw i).getLsbD bit = false := by
  simp only [screenFlag, orRegisters_false]
  constructor
  · intro h i hi
    have hp : 0 < regs := by rcases hr with rfl | rfl <;> omega
    have hind := Gilbreath.Phase2.register_index_inverse regs i hp
    have hl : i/regs < 32 := by rcases hr with rfl | rfl <;> omega
    have hj := (validCount_exact regs (i/regs) (i%regs) hr).2
      ⟨Nat.mod_lt _ hp, by rw [hind]; exact hi⟩
    simpa only [hind] using h (i/regs) hl (i%regs) hj
  · intro h lane _ j hj
    exact h _ ((validCount_exact regs lane j hr).1 hj).2

def registerRaw (regs s : Nat) (lo hi : Nat → Int) (i : Nat) : BitVec 32 :=
  packedHalf2 (registerRun regs s lo i) (registerRun regs s hi i)

theorem registerRaw_low_active (regs s : Nat) (lo hi : Nat → Int) (i : Nat)
    (hbound : ∀ j, (lo j).natAbs ≤ 2048) (hcone : i+s < 32*regs) :
    (registerRaw regs s lo hi i).getLsbD 14 = true ↔
      2 ≤ row (fun j => (lo j).natAbs) s i := by
  have he := registerRun_exact regs s lo i hcone
  have hb : (registerRun regs s lo i).natAbs ≤ 2048 := by
    rw [he]; exact row_bounded _ 2048 s i hbound
  simp only [registerRaw, packedHalf2_low]
  rw [encodeSigned_screen _ hb, he]

theorem registerRaw_high_active (regs s : Nat) (lo hi : Nat → Int) (i : Nat)
    (hbound : ∀ j, (hi j).natAbs ≤ 2048) (hcone : i+s < 32*regs) :
    (registerRaw regs s lo hi i).getLsbD 30 = true ↔
      2 ≤ row (fun j => (hi j).natAbs) s i := by
  have he := registerRun_exact regs s hi i hcone
  have hb : (registerRun regs s hi i).natAbs ≤ 2048 := by
    rw [he]; exact row_bounded _ 2048 s i hbound
  simp only [registerRaw, packedHalf2_high]
  rw [encodeSigned_screen _ hb, he]

/-- Source block_active assignment: partial-input blocks are forced active. -/
def blockFlag (regs s total b : Nat) (a : Nat → Nat) : Bool :=
  if 1024*b+32*regs ≤ total then
    screenFlag regs
      (registerRaw regs s (fun j => Int.ofNat (a (1024*b+j))) (fun _ => 0)) 14
  else true

theorem blockFlag_inactive_binary (regs s total b : Nat) (a : Nat → Nat)
    (hr : regs = 40 ∨ regs = 44) (hcap : 1024+s ≤ 32*regs)
    (ha : ∀ j, a j ≤ 2048) (hf : blockFlag regs s total b a = false) :
    BinaryOn (row a s) (1024*b) 1024 := by
  unfold blockFlag at hf
  split at hf
  · rename_i hfull
    have hs := (screenFlag_false regs _ 14 hr).1 hf
    intro i hlo hhi
    let p := i-1024*b
    have hp : p < 1024 := by dsimp [p]; omega
    have hactive := registerRaw_low_active regs s
      (fun j => Int.ofNat (a (1024*b+j))) (fun _ => 0) p
      (by intro j; exact ha _) (by omega)
    have hrp : row (fun j => (Int.ofNat (a (1024*b+j))).natAbs) s p = row a s i := by
      change row (fun j => a (1024*b+j)) s p = _
      rw [row_shift]
      congr 1
      dsimp [p]
      omega
    rw [hrp] at hactive
    have hz := hs p hp
    by_cases hb : row a s i ≤ 1
    · exact hb
    · have ht := hactive.2 (by omega)
      rw [hz] at ht
      contradiction
  · contradiction

/-- Increasing-d short-circuit scan of the source lookahead loop. -/
def flagScan (flags : Nat → Bool) : Nat → Nat → Bool
  | _, 0 => false
  | b, n+1 => if flags b then true else flagScan flags (b+1) n

theorem flagScan_false (flags : Nat → Bool) (b n : Nat) :
    flagScan flags b n = false ↔ ∀ d, d < n → flags (b+d) = false := by
  induction n generalizing b with
  | zero => simp [flagScan]
  | succ n ih =>
    simp only [flagScan]
    by_cases hf : flags b = true
    · simp only [hf, ↓reduceIte, Bool.true_eq_false, false_iff]
      intro h
      have h0 := h 0 (by omega)
      simp only [Nat.add_zero, hf] at h0
      contradiction
    · have hz : flags b = false := by cases h : flags b <;> simp_all
      simp only [hz, Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · intro h d hd
        cases d with
        | zero => simpa using hz
        | succ d => simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h d (by omega)
      · intro h d hd
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h (d+1) (by omega)

def queueNeed (flags : Nat → Bool) (numTotal b : Nat) : Bool :=
  if b+4 ≥ numTotal then true else flagScan flags b 5

theorem queueNeed_false (flags : Nat → Bool) (numTotal b : Nat) :
    queueNeed flags numTotal b = false ↔
      b+4 < numTotal ∧ ∀ d, d ≤ 4 → flags (b+d) = false := by
  unfold queueNeed
  split
  · simp_all
    omega
  · rename_i h
    rw [flagScan_false]
    constructor
    · intro hh; exact ⟨by omega, fun d hd => hh d (by omega)⟩
    · intro hh; exact fun d hd => hh.2 d (by omega)

/-- Concrete sequential queue model; CUDA atomic reservation ordering is abstracted. -/
def buildQueue (flags : Nat → Bool) (numTotal numCore : Nat) : List Nat :=
  (List.range numCore).filter (queueNeed flags numTotal)

theorem mem_buildQueue (flags : Nat → Bool) (numTotal numCore b : Nat) :
    b ∈ buildQueue flags numTotal numCore ↔
      b < numCore ∧ queueNeed flags numTotal b = true := by
  simp [buildQueue]

/-- Skipped-tile binary coverage is derived from executed screen flags and queue
selection. No row-binary or exact-screen-output assumption is present. -/
theorem skipped_tile_binary (regs s total numTotal numCore b t : Nat) (a : Nat → Nat)
    (hr : regs = 40 ∨ regs = 44) (hcap : 1024+s ≤ 32*regs)
    (ha : ∀ j, a j ≤ 2048) (hb : b < numCore) (ht : t ≤ 4096)
    (hskip : b ∉ buildQueue (fun q => blockFlag regs s total q a) numTotal numCore) :
    BinaryOn (row a (s+t)) (1024*b) 1024 := by
  have hn : queueNeed (fun q => blockFlag regs s total q a) numTotal b = false := by
    cases he : queueNeed (fun q => blockFlag regs s total q a) numTotal b
    · rfl
    · exact False.elim (hskip ((mem_buildQueue _ _ _ _).2 ⟨hb, he⟩))
  have hf := (queueNeed_false _ _ _).1 hn
  apply Gilbreath.Phase2.pass2a_lookahead a b s t ht
  intro d hd
  exact blockFlag_inactive_binary regs s total (b+d) a hr hcap ha (hf.2 d hd)

theorem encodeSigned_lt (z : Int) (hz : z.natAbs ≤ 2048) : encodeSigned z < 65536 :=
  (signed_table (decide (z < 0)) ⟨z.natAbs, by omega⟩).1

theorem encodeSigned_roundtrip (z : Int) (hz : z.natAbs ≤ 2048) :
    decodeInteger (encodeSigned z) = z := by
  have h := integer_roundtrip (decide (z < 0)) z.natAbs hz
  change decodeInteger (encodeSigned z) = _ at h
  by_cases hn : z < 0
  · have he : Int.ofNat z.natAbs = -z := Int.ofNat_natAbs_of_nonpos (by omega)
    simp only [hn, decide_true, ↓reduceIte] at h
    omega
  · have he : Int.ofNat z.natAbs = z := Int.natAbs_of_nonneg (by omega)
    simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte] at h
    omega

theorem signedDiff_bound (x y : Int) (hx : x.natAbs ≤ 2048) (hy : y.natAbs ≤ 2048) :
    (signedDiff x y).natAbs ≤ 2048 := by
  calc
    _ = absDiff x.natAbs y.natAbs := natAbs_sub_nat _ _
    _ ≤ 2048 := by unfold absDiff; omega

theorem encodeSigned_is_rne (z : Int) (hz : z.natAbs ≤ 2048) :
    RoundsNearestEven (z*2^24) ⟨encodeSigned z, encodeSigned_lt z hz⟩ := by
  have h := encoding_is_rne (decide (z < 0)) z.natAbs hz
  have ht : (if decide (z < 0) then -(Int.ofNat z.natAbs * 2^24)
      else Int.ofNat z.natAbs * 2^24) = z*2^24 := by
    by_cases hn : z < 0
    · have he : Int.ofNat z.natAbs = -z := Int.ofNat_natAbs_of_nonpos (by omega)
      simp only [hn, decide_true, ↓reduceIte]
      rw [he, Int.neg_mul, Int.neg_neg]
    · have he : Int.ofNat z.natAbs = z := Int.natAbs_of_nonneg (by omega)
      simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [he]
  rw [ht] at h
  exact h

/-- Bounded integer specialization of the half abs/subtract primitive. Its RNE
correctness is proved below; CUDA's instruction realization remains a primitive mapping. -/
def rawDiff (x y : Fin 65536) : Fin 65536 :=
  Fin.ofNat 65536 (encodeSigned (signedDiff (decodeInteger x.val) (decodeInteger y.val)))

def rawInput (input : Nat → Int) (i : Nat) : Fin 65536 :=
  Fin.ofNat 65536 (encodeSigned (input i))

def rawInnerWrites (old : Nat → Fin 65536) : Nat → Nat → Fin 65536
  | 0, j => old j
  | k+1, j => if j = k then rawDiff (rawInnerWrites old k k)
      (rawInnerWrites old k (k+1)) else rawInnerWrites old k j

theorem rawInnerWrites_spec (old : Nat → Fin 65536) (k j : Nat) :
    rawInnerWrites old k j = if j < k then rawDiff (old j) (old (j+1)) else old j := by
  induction k generalizing j with
  | zero => simp [rawInnerWrites]
  | succ k ih =>
    simp only [rawInnerWrites, ih]
    by_cases h : j = k
    · subst j; simp [show ¬ k+1 < k by omega]
    · have he : (j < k+1) = (j < k) := propext (by omega)
      simp [h, he]

def rawRegisterSweep (regs : Nat) (r : Nat → Fin 65536) (i : Nat) : Fin 65536 :=
  let lane := i/regs
  let j := i%regs
  let old := fun k => r (lane*regs+k)
  let capture := if lane+1 < 32 then r ((lane+1)*regs) else r (lane*regs)
  let updated := rawInnerWrites old (regs-1)
  if j = regs-1 then rawDiff (updated j) capture else updated j

def rawRegisterRun (regs : Nat) : Nat → (Nat → Fin 65536) → Nat → Fin 65536
  | 0, input => input
  | s+1, input => rawRegisterSweep regs (rawRegisterRun regs s input)

theorem rawRegisterSweep_interior (regs : Nat) (r : Nat → Fin 65536) (i : Nat)
    (hi : i+1 < 32*regs) :
    rawRegisterSweep regs r i = rawDiff (r i) (r (i+1)) := by
  have hr : 0 < regs := by omega
  have hmod : i%regs < regs := Nat.mod_lt _ hr
  have hind := Gilbreath.Phase2.register_index_inverse regs i hr
  unfold rawRegisterSweep
  simp only [rawInnerWrites_spec]
  by_cases hj : i%regs = regs-1
  · simp only [hj, Nat.lt_irrefl, ↓reduceIte]
    have hn : (i/regs+1)*regs = i+1 := by rw [Nat.add_mul]; omega
    have hl : i/regs+1 < 32 := by
      apply (Nat.mul_lt_mul_right hr).mp
      rw [hn]
      exact hi
    simp only [hl, ↓reduceIte, hn]
    congr 1
    congr 1
    omega
  · have hj' : i%regs < regs-1 := by omega
    simp only [hj, hj', ↓reduceIte]
    rw [hind]
    congr 1
    congr 1
    omega

/-- Raw-word program simulation is proved by executing writes and decoding operands;
canonical encoding equality is a conclusion, never an input certificate. -/
theorem rawRegisterRun_encoded (regs s : Nat) (input : Nat → Int)
    (hb : ∀ j, (input j).natAbs ≤ 2048) (i : Nat) (hi : i+s < 32*regs) :
    (rawRegisterRun regs s (rawInput input) i).val =
      encodeSigned (registerRun regs s input i) := by
  induction s generalizing i with
  | zero => exact Nat.mod_eq_of_lt (encodeSigned_lt _ (hb i))
  | succ s ih =>
    have hc (j : Nat) (hj : j+s < 32*regs) :
        (registerRun regs s input j).natAbs ≤ 2048 := by
      rw [registerRun_exact regs s input j hj]
      exact row_bounded _ 2048 s j hb
    change (rawRegisterSweep regs (rawRegisterRun regs s (rawInput input)) i).val = _
    rw [rawRegisterSweep_interior regs _ i (by omega)]
    change encodeSigned (signedDiff
      (decodeInteger (rawRegisterRun regs s (rawInput input) i).val)
      (decodeInteger (rawRegisterRun regs s (rawInput input) (i+1)).val)) % 65536 = _
    rw [ih i (by omega), ih (i+1) (by omega),
      encodeSigned_roundtrip _ (hc i (by omega)),
      encodeSigned_roundtrip _ (hc (i+1) (by omega))]
    change _ = encodeSigned (registerSweep regs (registerRun regs s input) i)
    rw [registerSweep_interior regs _ i (by omega)]
    exact Nat.mod_eq_of_lt (encodeSigned_lt _
      (signedDiff_bound _ _ (hc i (by omega)) (hc (i+1) (by omega))))

theorem rawDiff_is_rne (x y : Fin 65536)
    (hx : (decodeInteger x.val).natAbs ≤ 2048)
    (hy : (decodeInteger y.val).natAbs ≤ 2048) :
    RoundsNearestEven
      (signedDiff (decodeInteger x.val) (decodeInteger y.val)*2^24) (rawDiff x y) := by
  have hb := signedDiff_bound _ _ hx hy
  have he : rawDiff x y = ⟨encodeSigned (signedDiff (decodeInteger x.val) (decodeInteger y.val)),
      encodeSigned_lt _ hb⟩ := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt (encodeSigned_lt _ hb)
  rw [he]
  exact encodeSigned_is_rne _ hb

theorem orRegisters_congr (n : Nat) (a b : Nat → BitVec 32)
    (h : ∀ j, j < n → a j = b j) : orRegisters n a = orRegisters n b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [orRegisters]
    rw [ih (by intro j hj; exact h j (by omega)), h n (by omega)]

theorem screenFlag_congr (regs : Nat) (a b : Nat → BitVec 32) (bit : Nat)
    (hr : regs = 40 ∨ regs = 44) (h : ∀ i, i < 1024 → a i = b i) :
    screenFlag regs a bit = screenFlag regs b bit := by
  unfold screenFlag
  congr 1
  apply orRegisters_congr
  intro lane _
  apply orRegisters_congr
  intro j hj
  exact h _ ((validCount_exact regs lane j hr).1 hj).2

def packedRaw (lo hi : Fin 65536) : BitVec 32 :=
  (BitVec.ofNat 16 hi.val) ++ (BitVec.ofNat 16 lo.val)

/-- The source-style raw half-word register execution used by the screen. -/
def rawBlockFlag (regs s total b : Nat) (a : Nat → Nat) : Bool :=
  if 1024*b+32*regs ≤ total then
    screenFlag regs (fun i => packedRaw
      (rawRegisterRun regs s (rawInput (fun j => Int.ofNat (a (1024*b+j)))) i)
      (rawRegisterRun regs s (rawInput (fun _ => 0)) i)) 14
  else true

theorem rawBlockFlag_eq (regs s total b : Nat) (a : Nat → Nat)
    (hr : regs = 40 ∨ regs = 44) (hcap : 1024+s ≤ 32*regs)
    (ha : ∀ j, a j ≤ 2048) :
    rawBlockFlag regs s total b a = blockFlag regs s total b a := by
  unfold rawBlockFlag blockFlag
  split
  · apply screenFlag_congr regs _ _ 14 hr
    intro i hi
    unfold packedRaw registerRaw packedHalf2
    have hlo := rawRegisterRun_encoded regs s
      (fun j => Int.ofNat (a (1024*b+j))) (by intro j; exact ha _) i (by omega)
    have hhi := rawRegisterRun_encoded regs s (fun _ => (0 : Int))
      (by intro _; decide) i (by omega)
    rw [hlo, hhi]
  · rfl

/-- Entire source-style raw-register screen/queue path implies skipped-tile binary. -/
theorem raw_skipped_tile_binary (regs s total numTotal numCore b t : Nat) (a : Nat → Nat)
    (hr : regs = 40 ∨ regs = 44) (hcap : 1024+s ≤ 32*regs)
    (ha : ∀ j, a j ≤ 2048) (hb : b < numCore) (ht : t ≤ 4096)
    (hskip : b ∉ buildQueue (fun q => rawBlockFlag regs s total q a) numTotal numCore) :
    BinaryOn (row a (s+t)) (1024*b) 1024 := by
  have hf : (fun q => rawBlockFlag regs s total q a) =
      (fun q => blockFlag regs s total q a) := by
    funext q
    exact rawBlockFlag_eq regs s total q a hr hcap ha
  rw [hf] at hskip
  exact skipped_tile_binary regs s total numTotal numCore b t a hr hcap ha hb ht hskip

/-- Pass2B's eight640-output subtiles, each using32*28=896 input registers. -/
def subtileInput (a : Nat → Nat) (tile subtile : Nat) : Nat → Int :=
  fun j => Int.ofNat (a (tile+640*subtile+j))

theorem pass2b_subtile_exact (a : Nat → Nat) (tile subtile p : Nat) (hp : p < 640) :
    (registerRun 28 256 (subtileInput a tile subtile) p).natAbs =
      row a 256 (tile+640*subtile+p) := by
  rw [registerRun_exact 28 256 _ p (by omega)]
  change row (fun j => a ((tile+640*subtile)+j)) 256 p = _
  exact row_shift a (tile+640*subtile) 256 p

theorem pass2b_subtile_partition (i : Nat) (hi : i < 5120) :
    i/640 < 8 ∧ i%640 < 640 ∧ 640*(i/640)+i%640 = i := by omega

theorem pass2b_half2_index (warp half lane j : Nat) (_hh : half < 2) (_hl : lane < 32)
    (_hj : j < 28) :
    (2*warp+half)*640+lane*28+j = (2*warp+half)*640+(lane*28+j) ∧
    (lane*28+j < 640 → lane*28+j+256 < 32*28) := by omega

theorem pass2b_raw_active (a : Nat → Nat) (ha : ∀ j, a j ≤ 2048)
    (tile subtile p : Nat) (hp : p < 640) :
    bit14 (rawRegisterRun 28 256 (rawInput (subtileInput a tile subtile)) p).val = true ↔
      2 ≤ row a 256 (tile+640*subtile+p) := by
  rw [rawRegisterRun_encoded 28 256 _ (by intro j; exact ha _) p (by omega)]
  have he := pass2b_subtile_exact a tile subtile p hp
  have hb : (registerRun 28 256 (subtileInput a tile subtile) p).natAbs ≤ 2048 := by
    rw [he]
    exact row_bounded a 2048 _ _ ha
  rw [encodeSigned_screen _ hb, he]

def parityWordLoop (bits : Nat → Bool) : Nat → BitVec 64
  | 0 => 0#64
  | n+1 => parityWordLoop bits n ||| ((BitVec.ofBool (bits n)).setWidth 64 <<< n)

theorem singleBit_bit (b : Bool) (n bit : Nat) (hb : bit < 64) :
    (((BitVec.ofBool b).setWidth 64) <<< n).getLsbD bit =
      (if bit = n then b else false) := by
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBool]
  by_cases he : bit = n
  · subst bit; simp [hb]
  · by_cases hl : bit < n
    · simp [hb, hl, he]
    · have hn : bit-n ≠ 0 := by omega
      simp [hb, hl, he, hn]

theorem parityWordLoop_bit (bits : Nat → Bool) (n bit : Nat) (hn : n ≤ 64) (hb : bit < 64) :
    (parityWordLoop bits n).getLsbD bit = (if bit < n then bits bit else false) := by
  induction n with
  | zero => simp [parityWordLoop]
  | succ n ih =>
    rw [parityWordLoop, BitVec.getLsbD_or, ih (by omega), singleBit_bit _ n bit hb]
    by_cases hl : bit < n
    · have hne : bit ≠ n := by omega
      simp [hl, hne, show bit < n+1 by omega]
    · by_cases he : bit = n
      · subst bit; simp
      · simp [hl, he, show ¬ bit < n+1 by omega]

/-- The source64-bit parity packing loop, run on every input word. -/
def parityWord (a : Nat → Nat) (word : Nat) : BitVec 64 :=
  parityWordLoop (fun bit => Gilbreath.Phase2.parity (a (64*word+bit))) 64

theorem parityWord_bit (a : Nat → Nat) (word bit : Nat) (hb : bit < 64) :
    (parityWord a word).getLsbD bit = Gilbreath.Phase2.parity (a (64*word+bit)) := by
  unfold parityWord
  rw [parityWordLoop_bit _ 64 bit (by omega) hb]
  simp [hb]

def jumpedParity (a : Nat → Nat) (i : Nat) : Bool :=
  (parityWord a (i/64) ^^^ parityWord a (i/64+4)).getLsbD (i%64)

theorem jumpedParity_exact (a : Nat → Nat) (i : Nat) :
    jumpedParity a i = Gilbreath.Phase2.parity (row a 256 i) := by
  unfold jumpedParity
  rw [Gilbreath.Phase2.packed_jump256 a (parityWord a) (parityWord_bit a)
    (i/64) (i%64) (Nat.mod_lt _ (by decide))]
  have hi : 64*(i/64)+i%64 = i := by omega
  rw [hi]

def subtileRaw (a : Nat → Nat) (i : Nat) : Fin 65536 :=
  rawRegisterRun 28 256 (rawInput (subtileInput a 0 (i/640))) (i%640)

theorem subtileRaw_active (a : Nat → Nat) (ha : ∀ j, a j ≤ 2048) (i : Nat) :
    bit14 (subtileRaw a i).val = true ↔ 1 < row a 256 i := by
  unfold subtileRaw
  rw [pass2b_raw_active a ha 0 (i/640) (i%640) (Nat.mod_lt _ (by decide))]
  have hi : 0+640*(i/640)+i%640 = i := by omega
  rw [hi]
  omega

theorem subtileRaw_magnitude (a : Nat → Nat) (ha : ∀ j, a j ≤ 2048) (i : Nat) :
    (decodeInteger (subtileRaw a i).val).natAbs = row a 256 i := by
  unfold subtileRaw
  have hp : i%640 < 640 := Nat.mod_lt _ (by decide)
  rw [rawRegisterRun_encoded 28 256 _ (by intro j; exact ha _) (i%640) (by omega)]
  have he := pass2b_subtile_exact a 0 (i/640) (i%640) hp
  have hb : (registerRun 28 256 (subtileInput a 0 (i/640)) (i%640)).natAbs ≤ 2048 := by
    rw [he]; exact row_bounded a 2048 _ _ ha
  rw [encodeSigned_roundtrip _ hb, he]
  have hi : 0+640*(i/640)+i%640 = i := by omega
  rw [hi]

/-- Source unpack stores payload only for active words; inactive shared values stay
stale. Parity is independently computed from ALL input half-gaps. -/
def unpackedSeed (a : Nat → Nat) : Gilbreath.Phase2.SparseRow where
  payload i := if bit14 (subtileRaw a i).val then (decodeInteger (subtileRaw a i).val).natAbs else a i
  active i := bit14 (subtileRaw a i).val
  bits i := jumpedParity a i

theorem unpackedSeed_represents (a : Nat → Nat) (ha : ∀ j, a j ≤ 2048) :
    Gilbreath.Phase2.Represents (unpackedSeed a) (row a 256) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    change (if bit14 (subtileRaw a i).val then _ else _) = _
    by_cases hactive : bit14 (subtileRaw a i).val = true
    · simp only [hactive, ↓reduceIte, unpackedSeed]
      exact subtileRaw_magnitude a ha i
    · have hz : bit14 (subtileRaw a i).val = false := by cases h : bit14 (subtileRaw a i).val <;> simp_all
      have hrow : row a 256 i ≤ 1 := by
        have hn : ¬ 1 < row a 256 i := fun h => hactive ((subtileRaw_active a ha i).2 h)
        omega
      simp only [hz, Bool.false_eq_true, ↓reduceIte, unpackedSeed]
      change Gilbreath.Phase2.bitNat (jumpedParity a i) = row a 256 i
      rw [jumpedParity_exact]
      have hh : row a 256 i = 0 ∨ row a 256 i = 1 := by omega
      rcases hh with hh | hh <;> rw [hh] <;> rfl
  · intro i; exact subtileRaw_active a ha i
  · intro i; exact jumpedParity_exact a i

/-- Exact state after the modeled unpack, extended by arbitrary many sparse steps. -/
def completion (a : Nat → Nat) : Nat → Gilbreath.Phase2.SparseRow
  | 0 => unpackedSeed a
  | s+1 => Gilbreath.Phase2.sparseStep (completion a s)

theorem completion_exact (a : Nat → Nat) (ha : ∀ j, a j ≤ 2048) (s : Nat) :
    Gilbreath.Phase2.Represents (completion a s) (row a (256+s)) := by
  induction s with
  | zero => exact unpackedSeed_represents a ha
  | succ s ih =>
    have h := Gilbreath.Phase2.sparseStep_represents _ _ ih
    exact h

theorem subtile_loads_in_bounds (subtile j : Nat) (hs : subtile < 8) (hj : j < 32*28) :
    640*subtile+j < 5376 := by omega

theorem screenFlag_bit_congr (regs : Nat) (a b : Nat → BitVec 32) (bitA bitB : Nat)
    (hr : regs = 40 ∨ regs = 44)
    (h : ∀ i, i < 1024 → (a i).getLsbD bitA = (b i).getLsbD bitB) :
    screenFlag regs a bitA = screenFlag regs b bitB := by
  have hf : screenFlag regs a bitA = false ↔ screenFlag regs b bitB = false := by
    rw [screenFlag_false regs a bitA hr, screenFlag_false regs b bitB hr]
    constructor
    · intro hh i hi; rw [← h i hi]; exact hh i hi
    · intro hh i hi; rw [h i hi]; exact hh i hi
  cases ha : screenFlag regs a bitA <;> cases hb : screenFlag regs b bitB <;> simp_all

theorem paired_screen_low (regs s : Nat) (lo hi : Nat → Int)
    (hr : regs = 40 ∨ regs = 44) :
    screenFlag regs (registerRaw regs s lo hi) 14 =
      screenFlag regs (registerRaw regs s lo (fun _ => 0)) 14 := by
  apply screenFlag_bit_congr regs _ _ 14 14 hr
  intro i _
  simp only [registerRaw, packedHalf2_low]

theorem paired_screen_high (regs s : Nat) (lo hi : Nat → Int)
    (hr : regs = 40 ∨ regs = 44) :
    screenFlag regs (registerRaw regs s lo hi) 30 =
      screenFlag regs (registerRaw regs s hi (fun _ => 0)) 14 := by
  apply screenFlag_bit_congr regs _ _ 30 14 hr
  intro i _
  simp only [registerRaw, packedHalf2_high, packedHalf2_low]

/-- Every assignment uses the pre-step reconstructed operands, as in the source's
separate cur/nxt buffers. Only listed indices are written. -/
def writeMany {α : Type} (indices : List Nat) (values old : Nat → α) : Nat → α :=
  match indices with
  | [] => old
  | i::rest => writeMany rest values (fun j => if j = i then values i else old j)

theorem writeMany_spec {α : Type} (indices : List Nat) (values old : Nat → α) (j : Nat) :
    writeMany indices values old j = if j ∈ indices then values j else old j := by
  induction indices generalizing old with
  | nil => simp [writeMany]
  | cons i rest ih =>
    simp only [writeMany, ih, List.mem_cons]
    by_cases hr : j ∈ rest <;> by_cases he : j = i <;> simp_all

def nextValue (r : Gilbreath.Phase2.SparseRow) (i : Nat) : Nat :=
  denseValue (Gilbreath.Phase2.reconstruct r i) (Gilbreath.Phase2.reconstruct r (i+1))

def candidateList (r : Gilbreath.Phase2.SparseRow) (length : Nat) : List Nat :=
  (List.range length).filter (Gilbreath.Phase2.candidate r)

theorem candidateList_mem (r : Gilbreath.Phase2.SparseRow) (length i : Nat) :
    i ∈ candidateList r length ↔ i < length ∧ Gilbreath.Phase2.candidate r i = true := by
  simp [candidateList]

/-- Finite sparse execution: clear new_act; process candidates; write payload only
for nv>1; compute parity independently for every next-row position. -/
def finiteSparseStep (r : Gilbreath.Phase2.SparseRow) (length : Nat)
    (stale : Nat → Nat) : Gilbreath.Phase2.SparseRow where
  active := writeMany (candidateList r length) (fun i => decide (1 < nextValue r i)) (fun _ => false)
  payload := writeMany ((candidateList r length).filter (fun i => decide (1 < nextValue r i)))
    (nextValue r) stale
  bits i := r.bits i ^^ r.bits (i+1)

def RepresentsOn (r : Gilbreath.Phase2.SparseRow) (a : Nat → Nat) (length : Nat) : Prop :=
  ∀ i, i < length →
    Gilbreath.Phase2.reconstruct r i = a i ∧
    (r.active i = true ↔ 1 < a i) ∧ r.bits i = Gilbreath.Phase2.parity (a i)

theorem finiteSparseStep_exact (r : Gilbreath.Phase2.SparseRow) (a : Nat → Nat)
    (length : Nat) (stale : Nat → Nat) (h : RepresentsOn r a (length+1)) :
    RepresentsOn (finiteSparseStep r length stale)
      (fun i => absDiff (a i) (a (i+1))) length := by
  intro i hi
  have hl := h i (by omega)
  have hh := h (i+1) (by omega)
  have hv : nextValue r i = absDiff (a i) (a (i+1)) := by
    simp only [nextValue, denseValue_eq, hl.1, hh.1]
  have hc : 1 < nextValue r i → i ∈ candidateList r length := by
    intro hn
    apply (candidateList_mem r length i).2
    refine ⟨hi, ?_⟩
    have hd : 1 < a i ∨ 1 < a (i+1) := by
      by_cases h₁ : 1 < a i
      · exact Or.inl h₁
      · by_cases h₂ : 1 < a (i+1)
        · exact Or.inr h₂
        · have hb := absDiff_binary (a := a i) (b := a (i+1)) (by omega) (by omega)
          omega
    rcases hd with hd | hd
    · simp only [Gilbreath.Phase2.candidate, (hl.2.1).2 hd, Bool.true_or]
    · simp only [Gilbreath.Phase2.candidate, (hh.2.1).2 hd, Bool.or_true]
  have hact : (finiteSparseStep r length stale).active i = true ↔ 1 < nextValue r i := by
    change writeMany _ _ _ i = true ↔ _
    rw [writeMany_spec]
    by_cases hm : i ∈ candidateList r length
    · simp only [hm, ↓reduceIte, decide_eq_true_eq]
    · have hn : ¬ 1 < nextValue r i := fun hn => hm (hc hn)
      simp only [hm, ↓reduceIte, Bool.false_eq_true, false_iff]
      exact hn
  have hbits : (finiteSparseStep r length stale).bits i =
      Gilbreath.Phase2.parity (nextValue r i) := by
    simp only [finiteSparseStep, hl.2.2, hh.2.2, hv, Gilbreath.Phase2.parity_absDiff]
  refine ⟨?_, ?_, ?_⟩
  · change (if (finiteSparseStep r length stale).active i then _ else _) = _
    by_cases hn : 1 < nextValue r i
    · simp only [(hact).2 hn, ↓reduceIte]
      change writeMany _ _ _ i = _
      rw [writeMany_spec]
      have hm : i ∈ (candidateList r length).filter (fun j => decide (1 < nextValue r j)) := by
        simp only [List.mem_filter, decide_eq_true_eq]
        exact ⟨hc hn, hn⟩
      simp only [hm, ↓reduceIte, hv]
    · have hz : (finiteSparseStep r length stale).active i = false := by
        cases he : (finiteSparseStep r length stale).active i
        · rfl
        · exact False.elim (hn ((hact).1 he))
      simp only [hz, Bool.false_eq_true, ↓reduceIte, hbits]
      rw [← hv]
      have hd : nextValue r i = 0 ∨ nextValue r i = 1 := by omega
      rcases hd with hd | hd <;> rw [hd] <;> rfl
  · simpa only [hv] using hact
  · simpa only [hv] using hbits

def bitmapWord (bits : Nat → Bool) (word : Nat) : BitVec 64 :=
  parityWordLoop (fun bit => bits (64*word+bit)) 64

theorem bitmapWord_bit (bits : Nat → Bool) (word bit : Nat) (hb : bit < 64) :
    (bitmapWord bits word).getLsbD bit = bits (64*word+bit) := by
  unfold bitmapWord
  rw [parityWordLoop_bit _ 64 bit (by omega) hb]
  simp only [hb, ↓reduceIte]

/-- Exactly the source a_cur | (a_cur>>1) | (a_hi<<63) expression. -/
def candidateWord (r : Gilbreath.Phase2.SparseRow) (w : Nat) : BitVec 64 :=
  Gilbreath.Phase2.wordCandidates (bitmapWord r.active w) (bitmapWord r.active (w+1))

theorem candidateWord_bit (r : Gilbreath.Phase2.SparseRow) (w bit : Nat) (hb : bit < 64) :
    (candidateWord r w).getLsbD bit = Gilbreath.Phase2.candidate r (64*w+bit) := by
  unfold candidateWord
  rw [Gilbreath.Phase2.wordCandidates_bit _ _ bit hb, bitmapWord_bit _ w bit hb]
  by_cases h : bit < 63
  · simp only [h, ↓reduceIte]
    rw [bitmapWord_bit _ w (bit+1) (by omega)]
    rfl
  · simp only [h, ↓reduceIte]
    rw [bitmapWord_bit _ (w+1) 0 (by omega)]
    have hi : 64*(w+1)+0 = 64*w+bit+1 := by omega
    rw [hi]
    rfl

/-- Last-word clipping is performed before candidate enumeration. -/
def clippedCandidateWord (r : Gilbreath.Phase2.SparseRow) (length w : Nat) : BitVec 64 :=
  candidateWord r w &&& (if w = (length-1)/64 then Gilbreath.Phase2.tailMask (length%64)
    else BitVec.allOnes 64)

theorem clippedCandidateWord_bit (r : Gilbreath.Phase2.SparseRow)
    (length w bit : Nat) (hl : 0 < length) (hw : w < (length+63)/64) (hb : bit < 64) :
    (clippedCandidateWord r length w).getLsbD bit =
      (Gilbreath.Phase2.candidate r (64*w+bit) && decide (64*w+bit < length)) := by
  unfold clippedCandidateWord
  by_cases he : w = (length-1)/64
  · rw [ite_eq_left he]
    rw [Gilbreath.Phase2.clipWord_bit _ (length%64) bit (Nat.mod_lt _ (by decide)) hb,
      candidateWord_bit _ w bit hb]
    have hd : (length%64=0 ∨ bit<length%64) ↔ 64*w+bit<length := by
      rw [he]
      exact Gilbreath.Phase2.last_word_mask_domain length bit hl hb
    simp only [hd]
  · rw [ite_eq_right he]
    rw [BitVec.getLsbD_and, candidateWord_bit _ w bit hb, BitVec.getLsbD_allOnes]
    have hi : 64*w+bit < length := by omega
    simp only [hi, hb, decide_true, Bool.and_true]

/-- Integer semantics of ffsll(x)-1 on a nonzero word. -/
def firstSet (x : Nat) : Nat :=
  if x = 0 then 0 else if x%2 = 1 then 0 else firstSet (x/2)+1
termination_by x

def clearLowest (x : Nat) : Nat := x &&& (x-1)

theorem clearLowest_lt (x : Nat) (hx : 0 < x) : clearLowest x < x := by
  have h : x &&& (x-1) ≤ x-1 := Nat.and_le_right
  unfold clearLowest
  omega

theorem firstSet_spec (x : Nat) (hx : 0 < x) :
    x.testBit (firstSet x) = true ∧ ∀ i, i < firstSet x → x.testBit i = false := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    have hz : x ≠ 0 := by omega
    by_cases ho : x%2 = 1
    · rw [firstSet]
      simp only [hz, ho, ↓reduceIte, Nat.testBit_zero, decide_true]
      exact ⟨True.intro, by intro i hi; omega⟩
    · have he : x%2 = 0 := by have hh := Nat.mod_lt x (by decide : 0 < 2); omega
      have hd : 0 < x/2 := by omega
      have h := ih (x/2) (by omega) hd
      rw [firstSet]
      simp only [hz, ho, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · rw [← Nat.testBit_div_two]
        exact h.1
      · intro i hi
        cases i with
        | zero => simp only [Nat.testBit_zero, he]; rfl
        | succ i => rw [← Nat.testBit_div_two]; exact h.2 i (by omega)

/-- The source cand&=(cand-1) clears precisely the first set bit. -/
theorem clearLowest_bit (x i : Nat) (hx : 0 < x) :
    (clearLowest x).testBit i = if i = firstSet x then false else x.testBit i := by
  induction x using Nat.strongRecOn generalizing i with
  | ind x ih =>
    have hz : x ≠ 0 := by omega
    by_cases ho : x%2 = 1
    · have hd : (x-1)/2 = x/2 := by omega
      have he : (x-1)%2 = 0 := by omega
      rw [firstSet]
      simp only [hz, ho, ↓reduceIte]
      cases i with
      | zero =>
        change ((x &&& (x-1)).testBit 0) = _
        rw [Nat.testBit_and]
        simp [Nat.testBit_zero, ho, he]
      | succ i =>
        simp only [clearLowest, Nat.testBit_and]
        rw [← Nat.testBit_div_two, ← Nat.testBit_div_two, hd]
        simp only [Bool.and_self, Nat.succ_ne_zero, ↓reduceIte]
        
    · have he : x%2 = 0 := by have hh := Nat.mod_lt x (by decide : 0 < 2); omega
      have hd : 0 < x/2 := by omega
      have hdiv : (x-1)/2 = x/2-1 := by omega
      rw [firstSet]
      simp only [hz, ho, ↓reduceIte]
      cases i with
      | zero =>
        change ((x &&& (x-1)).testBit 0) = _
        rw [Nat.testBit_and]
        simp [Nat.testBit_zero, he]
      | succ i =>
        simp only [clearLowest, Nat.testBit_and]
        rw [← Nat.testBit_div_two, ← Nat.testBit_div_two, hdiv]
        have h := ih (x/2) (by omega) i hd
        change ((x/2) &&& (x/2-1)).testBit i = _ at h
        rw [Nat.testBit_and] at h
        rw [h]
        simp only [Nat.succ.injEq]

def scanCandidatesNat (x : Nat) : List Nat :=
  if x = 0 then [] else firstSet x :: scanCandidatesNat (clearLowest x)
termination_by x
decreasing_by apply clearLowest_lt; omega

theorem scanCandidatesNat_mem (x i : Nat) :
    i ∈ scanCandidatesNat x ↔ x.testBit i = true := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hz : x = 0
    · subst x; simp [scanCandidatesNat]
    · have hx : 0 < x := by omega
      rw [scanCandidatesNat]
      simp only [hz, ↓reduceIte, List.mem_cons,
        ih (clearLowest x) (clearLowest_lt x hx), clearLowest_bit x i hx]
      by_cases he : i = firstSet x
      · subst i
        simp [(firstSet_spec x hx).1]
      · simp only [he, ↓reduceIte, false_or]

/-- ffs index equals the library ctz primitive on every nonzero64-bit word. -/
theorem firstSet_eq_ctz (word : BitVec 64) (hw : word ≠ 0#64) :
    firstSet word.toNat = word.ctz.toNat := by
  have hx : 0 < word.toNat := by
    have hn : word.toNat ≠ 0 := by intro h; exact hw (BitVec.eq_of_toNat_eq h)
    omega
  have hs := firstSet_spec word.toNat hx
  have ht := BitVec.getLsbD_true_ctz_of_ne_zero hw
  by_cases hl : firstSet word.toNat < word.ctz.toNat
  · have hf := BitVec.getLsbD_false_of_lt_ctz (x := word) hl
    change word.toNat.testBit (firstSet word.toNat) = false at hf
    rw [hs.1] at hf
    contradiction
  · by_cases hr : word.ctz.toNat < firstSet word.toNat
    · have hf := hs.2 _ hr
      change word.toNat.testBit word.ctz.toNat = true at ht
      rw [ht] at hf
      contradiction
    · omega

theorem clearWord_toNat (word : BitVec 64) (hw : word ≠ 0#64) :
    (word &&& (word-1#64)).toNat = clearLowest word.toNat := by
  have hx : 0 < word.toNat := by
    have hn : word.toNat ≠ 0 := by intro h; exact hw (BitVec.eq_of_toNat_eq h)
    omega
  rw [BitVec.toNat_and, BitVec.toNat_sub_of_le (by simp only [BitVec.le_def]; change 1 ≤ word.toNat; omega)]
  rfl

theorem clearWord_bit (word : BitVec 64) (hw : word ≠ 0#64) (bit : Nat) :
    (word &&& (word-1#64)).getLsbD bit =
      (if bit = word.ctz.toNat then false else word.getLsbD bit) := by
  have hx : 0 < word.toNat := by
    have hn : word.toNat ≠ 0 := by intro h; exact hw (BitVec.eq_of_toNat_eq h)
    omega
  change ((word &&& (word-1#64)).toNat).testBit bit = _
  rw [clearWord_toNat word hw, clearLowest_bit word.toNat bit hx, firstSet_eq_ctz word hw]
  rfl

/-- Executable while(cand): emit ffsll(cand)-1, then cand&=(cand-1). -/
def scanWord (word : BitVec 64) : List Nat := scanCandidatesNat word.toNat

theorem scanWord_execution (word : BitVec 64) :
    scanWord word = if word = 0#64 then [] else
      word.ctz.toNat :: scanWord (word &&& (word-1#64)) := by
  unfold scanWord
  rw [scanCandidatesNat]
  by_cases hw : word = 0#64
  · subst word; simp
  · have hn : word.toNat ≠ 0 := by intro h; exact hw (BitVec.eq_of_toNat_eq h)
    simp only [hw, hn, ↓reduceIte]
    rw [firstSet_eq_ctz word hw, clearWord_toNat word hw]

theorem scanWord_mem (word : BitVec 64) (bit : Nat) :
    bit ∈ scanWord word ↔ word.getLsbD bit = true := scanCandidatesNat_mem word.toNat bit

/-- The source per-word ffs/clear-lowest-bit candidate enumeration. -/
def wordCandidateList (r : Gilbreath.Phase2.SparseRow) (length w : Nat) : List Nat :=
  (scanWord (clippedCandidateWord r length w)).map (fun bit => 64*w+bit)

theorem wordCandidateList_mem (r : Gilbreath.Phase2.SparseRow)
    (length w i : Nat) (hl : 0 < length) (hw : w < (length+63)/64) :
    i ∈ wordCandidateList r length w ↔
      64*w ≤ i ∧ i < 64*w+64 ∧ i < length ∧ Gilbreath.Phase2.candidate r i = true := by
  simp only [wordCandidateList, List.mem_map, scanWord_mem]
  constructor
  · rintro ⟨bit, hc, he⟩
    have hb : bit < 64 := BitVec.lt_of_getLsbD hc
    rw [clippedCandidateWord_bit r length w bit hl hw hb] at hc
    have ha := Bool.and_eq_true_iff.mp hc
    subst i
    exact ⟨by omega, by omega, of_decide_eq_true ha.2, ha.1⟩
  · intro h
    let bit := i-64*w
    have hb : bit < 64 := by dsimp [bit]; omega
    have hi : 64*w+bit = i := by dsimp [bit]; omega
    refine ⟨bit, ?_, hi⟩
    rw [clippedCandidateWord_bit r length w bit hl hw hb, hi]
    simp only [h.2.2.1, h.2.2.2, decide_true, Bool.and_self]

def executionCandidates (r : Gilbreath.Phase2.SparseRow) (length : Nat) : List Nat :=
  (List.range ((length+63)/64)).flatMap (wordCandidateList r length)

theorem executionCandidates_mem (r : Gilbreath.Phase2.SparseRow) (length i : Nat) :
    i ∈ executionCandidates r length ↔ i ∈ candidateList r length := by
  simp only [executionCandidates, List.mem_flatMap, List.mem_range, candidateList_mem]
  by_cases hl : 0 < length
  · constructor
    · rintro ⟨w, hw, hi⟩
      have h := (wordCandidateList_mem r length w i hl hw).1 hi
      exact ⟨h.2.2.1, h.2.2.2⟩
    · intro h
      have hw : i/64 < (length+63)/64 := by omega
      refine ⟨i/64, hw, ?_⟩
      apply (wordCandidateList_mem r length (i/64) i hl hw).2
      exact ⟨by omega, by omega, h.1, h.2⟩
  · have he : length = 0 := by omega
    subst length
    simp

/-- Shrinking finite-buffer sparse completion after the actual register/parity seed. -/
def finiteCompletion (a : Nat → Nat) (initialLength : Nat) (stale : Nat → Nat → Nat) :
    Nat → Gilbreath.Phase2.SparseRow
  | 0 => unpackedSeed a
  | s+1 => finiteSparseStep (finiteCompletion a initialLength stale s)
      (initialLength-(s+1)) (stale s)

theorem finiteCompletion_exact (a : Nat → Nat) (ha : ∀ j, a j ≤ 2048)
    (initialLength : Nat) (stale : Nat → Nat → Nat) (s : Nat) :
    RepresentsOn (finiteCompletion a initialLength stale s)
      (row a (256+s)) (initialLength-s) := by
  induction s with
  | zero =>
    have h := unpackedSeed_represents a ha
    intro i _
    exact ⟨h.1 i, h.2.1 i, h.2.2 i⟩
  | succ s ih =>
    by_cases hs : s+1 < initialLength
    · have hl : initialLength-(s+1)+1 = initialLength-s := by omega
      have h := finiteSparseStep_exact _ _ (initialLength-(s+1)) (stale s) (by rw [hl]; exact ih)
      exact h
    · intro i hi
      have hz : initialLength-(s+1) = 0 := by omega
      omega

theorem finiteCompletion_inactive_binary (a : Nat → Nat) (ha : ∀ j, a j ≤ 2048)
    (initialLength : Nat) (stale : Nat → Nat → Nat) (s : Nat)
    (inactive : ∀ i, i < initialLength-s → (finiteCompletion a initialLength stale s).active i = false) :
    BinaryOn (row a (256+s)) 0 (initialLength-s) := by
  intro i _ hi
  have h := finiteCompletion_exact a ha initialLength stale s i (by omega)
  have hz := inactive i (by omega)
  have hn : ¬ 1 < row a (256+s) i := by
    intro hn
    have ht := h.2.1.2 hn
    rw [hz] at ht
    contradiction
  omega

def wordSparseStep (r : Gilbreath.Phase2.SparseRow) (length : Nat)
    (stale : Nat → Nat) : Gilbreath.Phase2.SparseRow where
  active := writeMany (executionCandidates r length) (fun i => decide (1 < nextValue r i)) (fun _ => false)
  payload := writeMany ((executionCandidates r length).filter (fun i => decide (1 < nextValue r i)))
    (nextValue r) stale
  bits i := r.bits i ^^ r.bits (i+1)

theorem wordSparseStep_eq (r : Gilbreath.Phase2.SparseRow) (length : Nat) (stale : Nat → Nat) :
    wordSparseStep r length stale = finiteSparseStep r length stale := by
  unfold wordSparseStep finiteSparseStep
  congr 1
  · funext i
    simp only [writeMany_spec, List.mem_filter, executionCandidates_mem]
  · funext i
    simp only [writeMany_spec, executionCandidates_mem]

def wordCompletion (a : Nat → Nat) (initialLength : Nat) (stale : Nat → Nat → Nat) :
    Nat → Gilbreath.Phase2.SparseRow
  | 0 => unpackedSeed a
  | s+1 => wordSparseStep (wordCompletion a initialLength stale s)
      (initialLength-(s+1)) (stale s)

theorem wordCompletion_eq (a : Nat → Nat) (initialLength : Nat) (stale : Nat → Nat → Nat) (s : Nat) :
    wordCompletion a initialLength stale s = finiteCompletion a initialLength stale s := by
  induction s with
  | zero => rfl
  | succ s ih => simp only [wordCompletion, finiteCompletion, ih, wordSparseStep_eq]

theorem wordCompletion_exact (a : Nat → Nat) (ha : ∀ j, a j ≤ 2048)
    (initialLength : Nat) (stale : Nat → Nat → Nat) (s : Nat) :
    RepresentsOn (wordCompletion a initialLength stale s)
      (row a (256+s)) (initialLength-s) := by
  rw [wordCompletion_eq]
  exact finiteCompletion_exact a ha initialLength stale s

def overflowCheck (a : Nat → Nat) (length : Nat) : Bool :=
  (List.range length).any (fun i => decide (2048 < a i))

def paddedTile (a : Nat → Nat) (length i : Nat) : Nat :=
  if i < length then a i else 0

theorem paddedTile_bounded (a : Nat → Nat) (length : Nat)
    (ho : overflowCheck a length = false) : ∀ i, paddedTile a length i ≤ 2048 := by
  intro i
  unfold paddedTile
  split
  · rename_i hi
    have h := (List.any_eq_false.mp ho) i (List.mem_range.mpr hi)
    simp only [decide_eq_true_eq] at h
    omega
  · omega

theorem paddedTile_row (a : Nat → Nat) (length s i : Nat) (hi : i+s < length) :
    row (paddedTile a length) s i = row a s i := by
  apply row_locality
  intro j hj hk
  unfold paddedTile
  simp only [show j < length by omega, ↓reduceIte]

/-- Finite valid outputs agree with the unpadded input row even for a partial tile. -/
theorem padded_wordCompletion_exact (a : Nat → Nat) (tileLength : Nat)
    (ho : overflowCheck a tileLength = false) (_hsmall : 256 < tileLength)
    (stale : Nat → Nat → Nat) (s i : Nat) (hi : i < tileLength-256-s) :
    Gilbreath.Phase2.reconstruct
      (wordCompletion (paddedTile a tileLength) (tileLength-256) stale s) i = row a (256+s) i := by
  have h := wordCompletion_exact (paddedTile a tileLength) (paddedTile_bounded a tileLength ho)
    (tileLength-256) stale s i (by omega)
  rw [h.1]
  exact paddedTile_row a tileLength (256+s) i (by omega)

/-- Exact finite initialization guards in Pass2B's unpack and parity clipping. -/
def seedExecution (a : Nat → Nat) (length : Nat) : Gilbreath.Phase2.SparseRow where
  payload i := if i < length then (unpackedSeed a).payload i else a i
  active i := decide (i < length) && (unpackedSeed a).active i
  bits i := decide (i < length) && (unpackedSeed a).bits i

theorem seedExecution_exact (a : Nat → Nat) (ha : ∀ j, a j ≤ 2048) (length : Nat) :
    RepresentsOn (seedExecution a length) (row a 256) length := by
  intro i hi
  have h := unpackedSeed_represents a ha
  have he : Gilbreath.Phase2.reconstruct (seedExecution a length) i =
      Gilbreath.Phase2.reconstruct (unpackedSeed a) i := by
    unfold Gilbreath.Phase2.reconstruct
    simp only [seedExecution, hi, decide_true, Bool.true_and, ↓reduceIte]
  rw [he]
  exact ⟨h.1 i, by simpa only [seedExecution, hi, decide_true, Bool.true_and] using h.2.1 i,
    by simpa only [seedExecution, hi, decide_true, Bool.true_and] using h.2.2 i⟩

def wordExecution (a : Nat → Nat) (length : Nat) (stale : Nat → Nat → Nat) :
    Nat → Gilbreath.Phase2.SparseRow
  | 0 => seedExecution a length
  | s+1 => wordSparseStep (wordExecution a length stale s) (length-(s+1)) (stale s)

theorem wordExecution_exact (a : Nat → Nat) (ha : ∀ j, a j ≤ 2048)
    (length : Nat) (stale : Nat → Nat → Nat) (s : Nat) :
    RepresentsOn (wordExecution a length stale s) (row a (256+s)) (length-s) := by
  induction s with
  | zero => exact seedExecution_exact a ha length
  | succ s ih =>
    by_cases hs : s+1 < length
    · have hl : length-(s+1)+1 = length-s := by omega
      change RepresentsOn (wordSparseStep _ _ _) _ _
      rw [wordSparseStep_eq]
      exact finiteSparseStep_exact _ _ _ _ (by rw [hl]; exact ih)
    · intro i hi; omega

theorem wordExecution_active_outside (a : Nat → Nat) (length : Nat)
    (stale : Nat → Nat → Nat) (s i : Nat) (hi : length-s ≤ i) :
    (wordExecution a length stale s).active i = false := by
  cases s with
  | zero =>
    change (decide (i < length) && _) = false
    simp only [show ¬ i < length by omega, decide_false, Bool.false_and]
  | succ s =>
    change writeMany (executionCandidates _ (length-(s+1))) _ _ i = false
    rw [writeMany_spec]
    have hn : i ∉ executionCandidates (wordExecution a length stale s) (length-(s+1)) := by
      rw [executionCandidates_mem, candidateList_mem]
      omega
    simp only [hn, ↓reduceIte]

/-- The source word-nonzero checks followed by the CTA-wide any vote. -/
def anyActive (r : Gilbreath.Phase2.SparseRow) (length : Nat) : Bool :=
  (List.range ((length+63)/64)).any (fun w => decide (bitmapWord r.active w ≠ 0#64))

theorem anyActive_false (r : Gilbreath.Phase2.SparseRow) (length : Nat)
    (hout : ∀ i, length ≤ i → r.active i = false) :
    anyActive r length = false ↔ ∀ i, i < length → r.active i = false := by
  have he : anyActive r length = false ↔
      ∀ w, w < (length+63)/64 → bitmapWord r.active w = 0#64 := by
    simp only [anyActive, List.any_eq_false, List.mem_range, decide_eq_true_eq, Decidable.not_not]
  rw [he]
  constructor
  · intro h i hi
    have hw : i/64 < (length+63)/64 := by omega
    have hz := congrArg (fun word : BitVec 64 => word.getLsbD (i%64)) (h (i/64) hw)
    rw [bitmapWord_bit _ (i/64) (i%64) (Nat.mod_lt _ (by decide)), BitVec.getLsbD_zero] at hz
    have hind : 64*(i/64)+i%64 = i := by omega
    simpa only [hind] using hz
  · intro h w _
    apply BitVec.eq_of_getLsbD_eq
    intro bit hb
    rw [bitmapWord_bit _ w bit hb, BitVec.getLsbD_zero]
    by_cases hi : 64*w+bit < length
    · exact h _ hi
    · exact hout _ (by omega)

/-- A successful modeled source vote at a nonempty sparse row yields its binary row. -/
theorem wordExecution_settles_binary (a : Nat → Nat) (ha : ∀ j, a j ≤ 2048)
    (length : Nat) (stale : Nat → Nat → Nat) (s : Nat) (_hs : s < length)
    (settled : anyActive (wordExecution a length stale s) (length-s) = false) :
    BinaryOn (row a (256+s)) 0 (length-s) := by
  have inactive := (anyActive_false _ _ (fun i hi => wordExecution_active_outside a length stale s i hi)).1 settled
  intro i _ hi
  have h := wordExecution_exact a ha length stale s i (by omega)
  have hn : ¬ 1 < row a (256+s) i := by
    intro hn
    have ht := h.2.1.2 hn
    rw [inactive i (by omega)] at ht
    contradiction
  omega

theorem scanCandidatesNat_nodup (x : Nat) : (scanCandidatesNat x).Nodup := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hz : x = 0
    · subst x; simp [scanCandidatesNat]
    · have hx : 0 < x := by omega
      rw [scanCandidatesNat]
      simp only [hz, ↓reduceIte, List.nodup_cons]
      refine ⟨?_, ih (clearLowest x) (clearLowest_lt x hx)⟩
      intro h
      have hb := (scanCandidatesNat_mem (clearLowest x) (firstSet x)).1 h
      rw [clearLowest_bit x (firstSet x) hx] at hb
      simp only [↓reduceIte] at hb
      contradiction

theorem scanWord_nodup (word : BitVec 64) : (scanWord word).Nodup :=
  scanCandidatesNat_nodup word.toNat

theorem scanWord_indices (word : BitVec 64) (bit : Nat) (h : bit ∈ scanWord word) : bit < 64 :=
  BitVec.lt_of_getLsbD ((scanWord_mem word bit).1 h)

theorem sparse_word_unique_owner (w₁ w₂ bit₁ bit₂ : Nat)
    (hb₁ : bit₁ < 64) (hb₂ : bit₂ < 64) (he : 64*w₁+bit₁ = 64*w₂+bit₂) :
    w₁ = w₂ ∧ bit₁ = bit₂ := by omega

theorem sparse_word_read_bounds (nextLength w bit : Nat)
    (_hw : w < (nextLength+63)/64) (hb : bit < 64) (hi : 64*w+bit < nextLength) :
    w < (nextLength+1+63)/64 ∧
      (bit = 63 → w+1 < (nextLength+1+63)/64) := by omega

theorem rawRegisterRun_locality (regs s : Nat) (a b : Nat → Fin 65536) (i : Nat)
    (hc : i+s < 32*regs) (he : ∀ j, i ≤ j → j ≤ i+s → a j = b j) :
    rawRegisterRun regs s a i = rawRegisterRun regs s b i := by
  induction s generalizing i with
  | zero => exact he i (by omega) (by omega)
  | succ s ih =>
    change rawRegisterSweep regs _ i = rawRegisterSweep regs _ i
    rw [rawRegisterSweep_interior regs _ i (by omega), rawRegisterSweep_interior regs _ i (by omega)]
    rw [ih i (by omega) (by intro j hj hk; exact he j hj (by omega)),
      ih (i+1) (by omega) (by intro j hj hk; exact he j (by omega) (by omega))]

theorem rawBlockFlag_padding (regs s total b : Nat) (a : Nat → Nat)
    (hr : regs = 40 ∨ regs = 44) (hcap : 1024+s ≤ 32*regs) :
    rawBlockFlag regs s total b a = rawBlockFlag regs s total b (paddedTile a total) := by
  unfold rawBlockFlag
  split
  · rename_i hfull
    apply screenFlag_congr regs _ _ 14 hr
    intro i hi
    unfold packedRaw
    congr 2
    apply congrArg Fin.val
    apply rawRegisterRun_locality regs s _ _ i (by omega)
    intro j hj hk
    unfold rawInput
    congr 1
    unfold paddedTile
    simp only [show 1024*b+j < total by omega, ↓reduceIte]
  · rfl

/-- Finite-input screen/queue soundness from the executed overflow check, without
a global bound on nonexistent inputs or any exact-output certificate. -/
theorem checked_raw_skipped_tile_binary
    (regs s total numTotal numCore b t : Nat) (a : Nat → Nat)
    (hr : regs = 40 ∨ regs = 44) (hcap : 1024+s ≤ 32*regs)
    (ho : overflowCheck a total = false) (hb : b < numCore) (ht : t ≤ 4096)
    (hskip : b ∉ buildQueue (fun q => rawBlockFlag regs s total q a) numTotal numCore) :
    BinaryOn (row a (s+t)) (1024*b) 1024 := by
  have hn : queueNeed (fun q => rawBlockFlag regs s total q a) numTotal b = false := by
    cases he : queueNeed (fun q => rawBlockFlag regs s total q a) numTotal b
    · rfl
    · exact False.elim (hskip ((mem_buildQueue _ _ _ _).2 ⟨hb, he⟩))
  have hf := (queueNeed_false _ _ _).1 hn
  have hf4 := hf.2 4 (by omega)
  have hfull : 1024*(b+4)+32*regs ≤ total := by
    by_cases h : 1024*(b+4)+32*regs ≤ total
    · exact h
    · simp only [rawBlockFlag, h, ↓reduceIte] at hf4
      contradiction
  have heq : (fun q => rawBlockFlag regs s total q a) =
      (fun q => rawBlockFlag regs s total q (paddedTile a total)) := by
    funext q
    exact rawBlockFlag_padding regs s total q a hr hcap
  rw [heq] at hskip
  have hp := raw_skipped_tile_binary regs s total numTotal numCore b t (paddedTile a total)
    hr hcap (paddedTile_bounded a total ho) hb ht hskip
  intro i hlo hhi
  have hh := hp i hlo hhi
  rw [paddedTile_row a total (s+t) i (by omega)] at hh
  exact hh

/-- The exact source new_act accumulator, visiting emitted candidate bits in order. -/
def activeOrLoop (indices : List Nat) (test : Nat → Bool) (acc : BitVec 64) : BitVec 64 :=
  match indices with
  | [] => acc
  | bit::rest => if test bit then activeOrLoop rest test (acc ||| (1#64 <<< bit))
      else activeOrLoop rest test acc

theorem activeOrLoop_bit (indices : List Nat) (test : Nat → Bool) (acc : BitVec 64)
    (bit : Nat) (hb : bit < 64) :
    (activeOrLoop indices test acc).getLsbD bit =
      (acc.getLsbD bit || (decide (bit ∈ indices) && test bit)) := by
  induction indices generalizing acc with
  | nil => simp [activeOrLoop]
  | cons head rest ih =>
    cases ht : test head
    · simp only [activeOrLoop, ht, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      by_cases he : bit = head
      · subst bit; simp [List.mem_cons, ht]
      · simp [List.mem_cons, he]
    · simp only [activeOrLoop, ht, ↓reduceIte]
      rw [ih, BitVec.getLsbD_or]
      have hs : (1#64 <<< head).getLsbD bit = if bit = head then true else false :=
        singleBit_bit true head bit hb
      rw [hs]
      by_cases he : bit = head
      · subst bit; simp [List.mem_cons, ht]
      · simp [List.mem_cons, he]

def sourceNewActiveWord (r : Gilbreath.Phase2.SparseRow) (length w : Nat) : BitVec 64 :=
  activeOrLoop (scanWord (clippedCandidateWord r length w))
    (fun bit => decide (1 < nextValue r (64*w+bit))) 0#64

theorem finiteSparseStep_active_formula (r : Gilbreath.Phase2.SparseRow)
    (length : Nat) (stale : Nat → Nat) (i : Nat) :
    (finiteSparseStep r length stale).active i =
      if i < length ∧ Gilbreath.Phase2.candidate r i = true then decide (1 < nextValue r i) else false := by
  change writeMany _ _ _ i = _
  simp only [writeMany_spec, candidateList_mem]

theorem sourceNewActiveWord_bit (r : Gilbreath.Phase2.SparseRow)
    (length w bit : Nat) (stale : Nat → Nat)
    (hl : 0 < length) (hw : w < (length+63)/64) (hb : bit < 64) :
    (sourceNewActiveWord r length w).getLsbD bit =
      (wordSparseStep r length stale).active (64*w+bit) := by
  unfold sourceNewActiveWord
  rw [activeOrLoop_bit _ _ _ bit hb, BitVec.getLsbD_zero, Bool.false_or]
  have hm : decide (bit ∈ scanWord (clippedCandidateWord r length w)) =
      (clippedCandidateWord r length w).getLsbD bit := by
    cases hc : (clippedCandidateWord r length w).getLsbD bit <;> simp [scanWord_mem, hc]
  rw [hm, clippedCandidateWord_bit r length w bit hl hw hb,
    wordSparseStep_eq, finiteSparseStep_active_formula]
  by_cases hi : 64*w+bit < length <;>
    cases hc : Gilbreath.Phase2.candidate r (64*w+bit) <;> simp [hi]

/-- The actual source b_nxt expression, independently of candidate activity. -/
def sourceParityWord (r : Gilbreath.Phase2.SparseRow) (w : Nat) : BitVec 64 :=
  Gilbreath.Phase2.wordParityStep (bitmapWord r.bits w) (bitmapWord r.bits (w+1))

theorem sourceParityWord_bit (r : Gilbreath.Phase2.SparseRow) (w bit : Nat) (hb : bit < 64) :
    (sourceParityWord r w).getLsbD bit = (r.bits (64*w+bit) ^^ r.bits (64*w+bit+1)) := by
  unfold sourceParityWord
  rw [Gilbreath.Phase2.wordParityStep_bit _ _ bit hb, bitmapWord_bit _ w bit hb]
  by_cases h : bit < 63
  · simp only [h, ↓reduceIte]
    rw [bitmapWord_bit _ w (bit+1) (by omega)]
    rfl
  · simp only [h, ↓reduceIte]
    rw [bitmapWord_bit _ (w+1) 0 (by omega)]
    have hi : 64*(w+1)+0 = 64*w+bit+1 := by omega
    rw [hi]

/-- Logical current/other shared buffers; advance writes other and swaps them. -/
structure DenseBuffers where
  current : Nat → Nat
  other : Nat → Nat

def denseAdvance (buffers : DenseBuffers) (nextLength : Nat) : DenseBuffers where
  current := writeMany (List.range nextLength)
    (fun i => denseValue (buffers.current i) (buffers.current (i+1))) buffers.other
  other := buffers.current

theorem denseAdvance_at (buffers : DenseBuffers) (length i : Nat) (hi : i < length) :
    (denseAdvance buffers length).current i = absDiff (buffers.current i) (buffers.current (i+1)) := by
  simp only [denseAdvance, writeMany_spec, List.mem_range, hi, ↓reduceIte, denseValue_eq]

def denseAny (buffers : DenseBuffers) (length : Nat) : Bool :=
  (List.range length).any (fun i => decide (1 < buffers.current i))

theorem denseAny_false (buffers : DenseBuffers) (length : Nat) :
    denseAny buffers length = false ↔ ∀ i, i < length → buffers.current i ≤ 1 := by
  simp only [denseAny, List.any_eq_false, List.mem_range, decide_eq_true_eq]
  constructor <;> intro h i hi <;> have hh := h i hi <;> omega

/-- The <=256 source fallback: check current row, handle singleton, write nxt,
barrier/swap, then advance the source s loop. fuel=max_k_limit+1. -/
def tinyControl : Nat → Nat → Nat → DenseBuffers → Option Nat
  | 0, _, _, _ => none
  | fuel+1, tileLength, step, buffers =>
      if tileLength ≤ step then none
      else if denseAny buffers (tileLength-step) then
        if tileLength-step ≤ 1 then none
        else tinyControl fuel tileLength (step+1) (denseAdvance buffers (tileLength-(step+1)))
      else some (step+1)

theorem tinyControl_sound (fuel tileLength step : Nat) (buffers : DenseBuffers)
    (a : Nat → Nat) (K : Nat)
    (hinv : ∀ i, i < tileLength-step → buffers.current i = row a step i)
    (h : tinyControl fuel tileLength step buffers = some K) :
    step+1 ≤ K ∧ K ≤ step+fuel ∧ K-1 < tileLength ∧
      BinaryOn (row a (K-1)) 0 (tileLength-(K-1)) := by
  induction fuel generalizing step buffers K with
  | zero => simp only [tinyControl] at h; contradiction
  | succ fuel ih =>
    simp only [tinyControl] at h
    split at h
    · contradiction
    · rename_i hlen
      split at h
      · rename_i hany
        split at h
        · contradiction
        · rename_i hsize
          have hnext : ∀ i, i < tileLength-(step+1) →
              (denseAdvance buffers (tileLength-(step+1))).current i = row a (step+1) i := by
            intro i hi
            rw [denseAdvance_at _ _ _ hi, hinv i (by omega), hinv (i+1) (by omega)]
            rfl
          have hh := ih (step+1) _ K hnext h
          exact ⟨by omega, by omega, hh.2.2.1, hh.2.2.2⟩
      · rename_i hany
        have hz : denseAny buffers (tileLength-step) = false := by
          cases he : denseAny buffers (tileLength-step) <;> simp_all
        have hk : K = step+1 := by simpa only [Option.some.injEq] using h.symm
        subst K
        refine ⟨by omega, by omega, by omega, ?_⟩
        intro i _ hi
        have hb := (denseAny_false buffers (tileLength-step)).1 hz i (by omega)
        rw [hinv i (by omega)] at hb
        simpa only [Nat.add_sub_cancel] using hb

theorem dense_int_u16_safe (a b : Nat) (ha : a ≤ 2048) (hb : b ≤ 2048) :
    -(2^31 : Int) ≤ (a : Int)-(b : Int) ∧ (a : Int)-(b : Int) < 2^31 ∧
      absDiff a b < 65536 := by unfold absDiff; omega

/-- Source sparse loop body, after the separate any256 check. `step` counts
additional differences after256; fuel=max_k_limit-256. -/
def sparseControl : Nat → Nat → Nat → Gilbreath.Phase2.SparseRow →
    (Nat → Nat → Nat) → Option Nat
  | 0, _, _, _, _ => none
  | fuel+1, length, step, state, stale =>
      if length-step ≤ 1 then none
      else
        let next := wordSparseStep state (length-(step+1)) (stale step)
        if anyActive next (length-(step+1)) then sparseControl fuel length (step+1) next stale
        else some (256+step+2)

theorem wordSparseStep_active_outside (r : Gilbreath.Phase2.SparseRow) (length : Nat)
    (stale : Nat → Nat) (i : Nat) (hi : length ≤ i) :
    (wordSparseStep r length stale).active i = false := by
  change writeMany (executionCandidates _ length) _ _ i = false
  rw [writeMany_spec]
  have hn : i ∉ executionCandidates r length := by
    rw [executionCandidates_mem, candidateList_mem]
    omega
  simp only [hn, ↓reduceIte]

theorem sparseControl_sound (fuel length step : Nat) (state : Gilbreath.Phase2.SparseRow)
    (stale : Nat → Nat → Nat) (a : Nat → Nat) (K : Nat)
    (hinv : RepresentsOn state (row a (256+step)) (length-step))
    (h : sparseControl fuel length step state stale = some K) :
    257+step ≤ K ∧ K ≤ 257+step+fuel ∧ K-1 < length+256 ∧
      BinaryOn (row a (K-1)) 0 (length+256-(K-1)) := by
  induction fuel generalizing step state K with
  | zero => simp only [sparseControl] at h; contradiction
  | succ fuel ih =>
    simp only [sparseControl] at h
    split at h
    · contradiction
    · rename_i hsize
      let next := wordSparseStep state (length-(step+1)) (stale step)
      have hnext : RepresentsOn next (row a (256+(step+1))) (length-(step+1)) := by
        unfold next
        rw [wordSparseStep_eq]
        have hl : length-(step+1)+1 = length-step := by omega
        exact finiteSparseStep_exact _ _ _ _ (by rw [hl]; exact hinv)
      split at h
      · have hh := ih (step+1) next K hnext h
        exact ⟨by omega, by omega, hh.2.2.1, hh.2.2.2⟩
      · rename_i hany
        have hz : anyActive next (length-(step+1)) = false := by
          change ¬ anyActive next (length-(step+1)) = true at hany
          cases he : anyActive next (length-(step+1))
          · rfl
          · exact False.elim (hany he)
        have inactive := (anyActive_false next (length-(step+1))
          (fun i hi => wordSparseStep_active_outside state _ _ i hi)).1 hz
        have hk : K = 256+step+2 := by simpa only [Option.some.injEq] using h.symm
        subst K
        refine ⟨by omega, by omega, by omega, ?_⟩
        intro i _ hi
        have hv := hnext i (by omega)
        have hn : ¬ 1 < row a (256+(step+1)) i := by
          intro hn
          have ht := hv.2.1.2 hn
          rw [inactive i (by omega)] at ht
          contradiction
        have he : 256+step+2-1 = 256+(step+1) := by omega
        rw [he]
        omega

theorem overflowCheck_false (a : Nat → Nat) (length : Nat) :
    overflowCheck a length = false ↔ ∀ i, i < length → a i ≤ 2048 := by
  simp only [overflowCheck, List.any_eq_false, List.mem_range, decide_eq_true_eq]
  constructor <;> intro h i hi <;> have hh := h i hi <;> omega

/-- Source128-thread loading loop has42 positions per thread (5376/128). -/
def threadOverflow (a : Nat → Nat) (tileLength tid : Nat) : Bool :=
  (List.range 42).any (fun j => decide (2048 < paddedTile a tileLength (tid+128*j)))

def ctaOverflow (a : Nat → Nat) (tileLength : Nat) : Bool :=
  (List.range 128).any (threadOverflow a tileLength)

theorem ctaOverflow_eq (a : Nat → Nat) (tileLength : Nat) (hcap : tileLength ≤ 5376) :
    ctaOverflow a tileLength = overflowCheck a tileLength := by
  have he : ctaOverflow a tileLength = false ↔ overflowCheck a tileLength = false := by
    simp only [ctaOverflow, threadOverflow, List.any_eq_false, List.mem_range,
      Bool.not_eq_true, decide_eq_true_eq, overflowCheck_false]
    constructor
    · intro h i hi
      have ht : i%128 < 128 := Nat.mod_lt _ (by decide)
      have hj : i/128 < 42 := by omega
      have hh := h (i%128) ht (i/128) hj
      have hind : i%128+128*(i/128) = i := by omega
      rw [hind] at hh
      simp only [paddedTile, hi, ↓reduceIte] at hh
      omega
    · intro h tid _ j _ hn
      unfold paddedTile at hn
      split at hn
      · rename_i hi
        have hb := h _ hi
        omega
      · omega
  cases h₁ : ctaOverflow a tileLength <;> cases h₂ : overflowCheck a tileLength <;> simp_all

theorem load_indices (i : Nat) (hi : i < 5376) :
    i%128 < 128 ∧ i/128 < 42 ∧ i%128+128*(i/128) = i := by omega

def sparseSettlement (a : Nat → Nat) (tileLength maxSteps : Nat)
    (stale : Nat → Nat → Nat) : Option Nat :=
  let length := tileLength-256
  let seed := seedExecution a length
  if anyActive seed length then sparseControl (maxSteps-256) length 0 seed stale else some 257

theorem sparseSettlement_sound (a : Nat → Nat) (ha : ∀ j, a j ≤ 2048)
    (tileLength maxSteps : Nat) (hsize : 256 < tileLength) (stale : Nat → Nat → Nat)
    (K : Nat) (h : sparseSettlement a tileLength maxSteps stale = some K) :
    257 ≤ K ∧ (K ≤ maxSteps+1 ∨ K = 257) ∧ K-1 < tileLength ∧
      BinaryOn (row a (K-1)) 0 (tileLength-(K-1)) := by
  unfold sparseSettlement at h
  dsimp only at h
  have hinv := seedExecution_exact a ha (tileLength-256)
  have hlen : tileLength-256+256 = tileLength := by omega
  split at h
  · have hh := sparseControl_sound (maxSteps-256) (tileLength-256) 0 _ stale a K
      (by simpa only [Nat.add_zero, Nat.sub_zero] using hinv) h
    rw [hlen] at hh
    refine ⟨by omega, ?_, hh.2.2.1, hh.2.2.2⟩
    by_cases hm : 256 ≤ maxSteps
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · rename_i hany
    have hz : anyActive (seedExecution a (tileLength-256)) (tileLength-256) = false := by
      cases he : anyActive (seedExecution a (tileLength-256)) (tileLength-256)
      · rfl
      · exact False.elim (hany he)
    have hout : ∀ i, tileLength-256 ≤ i → (seedExecution a (tileLength-256)).active i = false := by
      intro i hi
      simp only [seedExecution, show ¬ i < tileLength-256 by omega, decide_false, Bool.false_and]
    have inactive := (anyActive_false (seedExecution a (tileLength-256)) (tileLength-256) hout).1 hz
    have hk : K = 257 := by simpa only [Option.some.injEq] using h.symm
    subst K
    refine ⟨by omega, Or.inr rfl, by omega, ?_⟩
    intro i _ hi
    have hv := hinv i (by omega)
    have hn : ¬ 1 < row a 256 i := by
      intro hn
      have ht := hv.2.1.2 hn
      rw [inactive i (by omega)] at ht
      exact Bool.noConfusion ht
    change row a 256 i ≤ 1
    exact Nat.le_of_not_gt hn

structure TileSettlement where
  k_window : Nat
  unresolved : Bool
  overflow : Bool

def optionResult : Option Nat → TileSettlement
  | none => ⟨0, true, false⟩
  | some K => ⟨K, false, false⟩

/-- Source result-field projection, including empty-tile early return, executed
128-thread overflow check, <=256 ping-pong fallback, seeded any256 check and
for(s=256;s<max_k_limit;s++) sparse completion. core_max_k is intentionally separate. -/
def pass2BResult (a : Nat → Nat) (tileLength maxSteps : Nat)
    (denseOther : Nat → Nat) (stale : Nat → Nat → Nat) : TileSettlement :=
  if tileLength = 0 then ⟨1, false, false⟩
  else if ctaOverflow a tileLength then ⟨0, true, true⟩
  else if tileLength ≤ 256 then optionResult
    (tinyControl (maxSteps+1) tileLength 0 ⟨paddedTile a tileLength, denseOther⟩)
  else optionResult (sparseSettlement (paddedTile a tileLength) tileLength maxSteps stale)

theorem binary_unpad (a : Nat → Nat) (tileLength steps : Nat)
    (h : BinaryOn (row (paddedTile a tileLength) steps) 0 (tileLength-steps)) :
    BinaryOn (row a steps) 0 (tileLength-steps) := by
  intro i hlo hhi
  have hh := h i hlo hhi
  rw [paddedTile_row a tileLength steps i (by omega)] at hh
  exact hh

/-- Successful source-shaped Pass2B result: exact returned row, including the tiny
ping-pong fallback and overflow branch. It does not assume a binary row certificate. -/
theorem pass2BResult_success_sound (a : Nat → Nat) (tileLength maxSteps : Nat)
    (denseOther : Nat → Nat) (stale : Nat → Nat → Nat) (K : Nat)
    (hcap : tileLength ≤ 5376)
    (hsuccess : (pass2BResult a tileLength maxSteps denseOther stale).unresolved = false)
    (hK : (pass2BResult a tileLength maxSteps denseOther stale).k_window = K) :
    1 ≤ K ∧ (K ≤ maxSteps+1 ∨ K = 257) ∧ (tileLength = 0 ∨ K-1 < tileLength) ∧
      BinaryOn (row a (K-1)) 0 (tileLength-(K-1)) := by
  by_cases hzero : tileLength = 0
  · have hr : pass2BResult a tileLength maxSteps denseOther stale = ⟨1, false, false⟩ := by
      simp only [pass2BResult, hzero, ↓reduceIte]
    rw [hr] at hK
    have hk : K = 1 := hK.symm
    subst K
    refine ⟨by omega, Or.inl (by omega), Or.inl hzero, ?_⟩
    intro i _ hi
    omega
  · by_cases hov : ctaOverflow a tileLength = true
    · have hr : pass2BResult a tileLength maxSteps denseOther stale = ⟨0, true, true⟩ := by
        simp only [pass2BResult, hzero, hov, ↓reduceIte]
      rw [hr] at hsuccess
      contradiction
    · have hoz : ctaOverflow a tileLength = false := by cases he : ctaOverflow a tileLength <;> simp_all
      have ho : overflowCheck a tileLength = false := by rw [← ctaOverflow_eq a tileLength hcap]; exact hoz
      have hb := paddedTile_bounded a tileLength ho
      by_cases htiny : tileLength ≤ 256
      · have hr : pass2BResult a tileLength maxSteps denseOther stale = optionResult
            (tinyControl (maxSteps+1) tileLength 0 ⟨paddedTile a tileLength, denseOther⟩) := by
          simp only [pass2BResult, hzero, hoz, htiny, Bool.false_eq_true, ↓reduceIte]
        rw [hr] at hsuccess hK
        cases he : tinyControl (maxSteps+1) tileLength 0 ⟨paddedTile a tileLength, denseOther⟩ with
        | none => simp only [he, optionResult] at hsuccess; contradiction
        | some j =>
          simp only [he, optionResult] at hK
          have hk : K = j := hK.symm
          subst K
          have hs := tinyControl_sound (maxSteps+1) tileLength 0
            ⟨paddedTile a tileLength, denseOther⟩ (paddedTile a tileLength) j
            (by intro i hi; rfl) he
          refine ⟨by omega, Or.inl (by omega), Or.inr hs.2.2.1, ?_⟩
          exact binary_unpad a tileLength (j-1) hs.2.2.2
      · have hr : pass2BResult a tileLength maxSteps denseOther stale = optionResult
            (sparseSettlement (paddedTile a tileLength) tileLength maxSteps stale) := by
          simp only [pass2BResult, hzero, hoz, htiny, Bool.false_eq_true, ↓reduceIte]
        rw [hr] at hsuccess hK
        cases he : sparseSettlement (paddedTile a tileLength) tileLength maxSteps stale with
        | none => simp only [he, optionResult] at hsuccess; contradiction
        | some j =>
          simp only [he, optionResult] at hK
          have hk : K = j := hK.symm
          subst K
          have hs := sparseSettlement_sound (paddedTile a tileLength) hb tileLength maxSteps
            (by omega) stale j he
          exact ⟨by omega, hs.2.1, Or.inr hs.2.2.1, binary_unpad a tileLength (j-1) hs.2.2.2⟩

theorem pass2BResult_binary (a : Nat → Nat) (tileLength maxSteps : Nat)
    (denseOther : Nat → Nat) (stale : Nat → Nat → Nat)
    (hcap : tileLength ≤ 5376)
    (h : (pass2BResult a tileLength maxSteps denseOther stale).unresolved = false) :
    BinaryOn (row a ((pass2BResult a tileLength maxSteps denseOther stale).k_window-1)) 0
      (tileLength-((pass2BResult a tileLength maxSteps denseOther stale).k_window-1)) :=
  (pass2BResult_success_sound a tileLength maxSteps denseOther stale _ hcap h rfl).2.2.2

/-- Requested host-facing projection: Some K means unresolved=0 and overflow=0;
None includes both failure channels. Buffer contents outside newly written active
positions are supplied explicitly and may be arbitrary. -/
def pass2bSettlement (input : Nat → Nat) (tileLength maxSteps : Nat)
    (denseOther : Nat → Nat) (stale : Nat → Nat → Nat) : Option Nat :=
  let result := pass2BResult input tileLength maxSteps denseOther stale
  if result.unresolved then none else some result.k_window

theorem pass2bSettlement_details (input : Nat → Nat) (tileLength maxSteps : Nat)
    (denseOther : Nat → Nat) (stale : Nat → Nat → Nat) (K : Nat)
    (hcap : tileLength ≤ 5376)
    (h : pass2bSettlement input tileLength maxSteps denseOther stale = some K) :
    1 ≤ K ∧ (K ≤ maxSteps+1 ∨ K = 257) ∧ (tileLength = 0 ∨ K-1 < tileLength) ∧
      BinaryOn (row input (K-1)) 0 (tileLength-(K-1)) := by
  unfold pass2bSettlement at h
  dsimp only at h
  split at h
  · contradiction
  · rename_i hu
    have hs : (pass2BResult input tileLength maxSteps denseOther stale).unresolved = false := by
      cases he : (pass2BResult input tileLength maxSteps denseOther stale).unresolved
      · rfl
      · exact False.elim (hu he)
    have hk : (pass2BResult input tileLength maxSteps denseOther stale).k_window = K := by
      exact Option.some.inj h
    exact pass2BResult_success_sound input tileLength maxSteps denseOther stale K hcap hs hk

theorem pass2bSettlement_sound (input : Nat → Nat) (tileLength maxSteps : Nat)
    (denseOther : Nat → Nat) (stale : Nat → Nat → Nat) (K : Nat)
    (hcap : tileLength ≤ 5376)
    (h : pass2bSettlement input tileLength maxSteps denseOther stale = some K) :
    BinaryOn (row input (K-1)) 0 (tileLength-(K-1)) :=
  (pass2bSettlement_details input tileLength maxSteps denseOther stale K hcap h).2.2.2

theorem pass2bSettlement_horizon (input : Nat → Nat) (tileLength maxSteps : Nat)
    (denseOther : Nat → Nat) (stale : Nat → Nat → Nat) (K : Nat)
    (hcap : tileLength ≤ 5376) (hm : maxSteps ≤ 4096)
    (h : pass2bSettlement input tileLength maxSteps denseOther stale = some K) : K ≤ 4097 := by
  have hh := (pass2bSettlement_details input tileLength maxSteps denseOther stale K hcap h).2.1
  omega

end Gilbreath.Phase2Execution
