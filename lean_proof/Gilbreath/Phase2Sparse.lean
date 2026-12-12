import Gilbreath.Triangle

namespace Gilbreath.Phase2

/-- Full-row parity is retained, even at active positions. -/
def parity (n : Nat) : Bool := n % 2 == 1

theorem parity_absDiff (a b : Nat) :
    parity (absDiff a b) = (parity a ^^ parity b) := by
  unfold parity absDiff
  have ha := Nat.mod_lt a (by decide : 0 < 2)
  have hb := Nat.mod_lt b (by decide : 0 < 2)
  by_cases h : a ≤ b <;>
    by_cases h₁ : a % 2 = 1 <;> by_cases h₂ : b % 2 = 1 <;>
    simp_all <;> omega

/-- F₂ difference iterate, independently of the values' magnitudes. -/
def frow (a : Nat → Bool) : Nat → Nat → Bool
  | 0, i => a i
  | s+1, i => frow a s i ^^ frow a s (i+1)

theorem row_parity (a : Nat → Nat) (s i : Nat) :
    parity (row a s i) = frow (fun j => parity (a j)) s i := by
  induction s generalizing i with
  | zero => rfl
  | succ s ih => simp only [row_succ, parity_absDiff, frow, ih]

theorem frow_add (a : Nat → Bool) (s t i : Nat) :
    frow a (s+t) i = frow (frow a s) t i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    change (frow a (s+t) i ^^ frow a (s+t) (i+1)) = _
    rw [ih, ih]
    rfl

theorem xor_four (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem frow_xor (a b : Nat → Bool) (s i : Nat) :
    frow (fun j => a j ^^ b j) s i = (frow a s i ^^ frow b s i) := by
  induction s generalizing i with
  | zero => rfl
  | succ s ih => simp only [frow, ih]; exact xor_four _ _ _ _

theorem frow_shift (a : Nat → Bool) (offset s i : Nat) :
    frow (fun j => a (j+offset)) s i = frow a s (i+offset) := by
  induction s generalizing i with
  | zero => rfl
  | succ s ih => simp only [frow, ih]; congr 2 <;> omega

/-- Frobenius: (1+shift)^(2^k) = 1+shift^(2^k), for every row. -/
theorem frobenius (a : Nat → Bool) (k i : Nat) :
    frow a (2^k) i = (a i ^^ a (i+2^k)) := by
  induction k generalizing a i with
  | zero => simp [frow]
  | succ k ih =>
    rw [Nat.pow_succ]
    have he : 2^k * 2 = 2^k + 2^k := by omega
    rw [he, frow_add, ih]
    rw [ih, ih]
    have hi : i + 2^k + 2^k = i + (2^k + 2^k) := by omega
    rw [hi]
    cases a i <;> cases a (i+2^k) <;> cases a (i+(2^k+2^k)) <;> decide

theorem parity_jump256 (a : Nat → Nat) (i : Nat) :
    parity (row a 256 i) = (parity (a i) ^^ parity (a (i+256))) := by
  rw [row_parity]
  exact frobenius (fun j => parity (a j)) 8 i

/-- Canonical sparse storage: payload at active positions, parity everywhere. -/
structure SparseRow where
  payload : Nat → Nat
  active : Nat → Bool
  bits : Nat → Bool

def bitNat (b : Bool) : Nat := if b then 1 else 0

def seed (a : Nat → Nat) : SparseRow where
  payload i := if 1 < a i then a i else 0
  active i := decide (1 < a i)
  bits i := parity (a i)

def reconstruct (r : SparseRow) (i : Nat) : Nat :=
  if r.active i then r.payload i else bitNat (r.bits i)

def Represents (r : SparseRow) (a : Nat → Nat) : Prop :=
  (∀ i, reconstruct r i = a i) ∧
  (∀ i, r.active i = true ↔ 1 < a i) ∧
  (∀ i, r.bits i = parity (a i))

theorem seed_represents (a : Nat → Nat) : Represents (seed a) a := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simp only [reconstruct, seed]
    by_cases h : 1 < a i
    · simp [h]
    · have h0 : a i = 0 ∨ a i = 1 := by omega
      rcases h0 with h0 | h0 <;> simp [h0, parity, bitNat]
  · intro i; simp [seed]
  · intro i; rfl

def candidate (r : SparseRow) (i : Nat) : Bool := r.active i || r.active (i+1)

theorem active_has_candidate (r : SparseRow) (a : Nat → Nat)
    (h : Represents r a) (i : Nat) (hn : 1 < absDiff (a i) (a (i+1))) :
    candidate r i = true := by
  have hh := h.2.1
  have hc : 1 < a i ∨ 1 < a (i+1) := by
    by_cases ha : 1 < a i
    · exact Or.inl ha
    · by_cases hb : 1 < a (i+1)
      · exact Or.inr hb
      · have hc := absDiff_binary (a := a i) (b := a (i+1)) (by omega) (by omega)
        omega
  rcases hc with hc | hc
  · simp [candidate, (hh i).2 hc]
  · simp [candidate, (hh (i+1)).2 hc]

/-- Actual sparse transition computes numeric differences only at candidate positions. -/
def sparseStep (r : SparseRow) : SparseRow where
  bits i := r.bits i ^^ r.bits (i+1)
  payload i := if candidate r i then
    absDiff (reconstruct r i) (reconstruct r (i+1)) else 0
  active i := candidate r i && decide (1 < absDiff (reconstruct r i) (reconstruct r (i+1)))

theorem sparseStep_represents (r : SparseRow) (a : Nat → Nat)
    (h : Represents r a) :
    Represents (sparseStep r) (fun i => absDiff (a i) (a (i+1))) := by
  have hc (i : Nat) : (sparseStep r).active i = true ↔ 1 < absDiff (a i) (a (i+1)) := by
    simp only [sparseStep, h.1, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun hh => hh.2, fun hh => ⟨active_has_candidate r a h i hh, hh⟩⟩
  have hp (i : Nat) : (sparseStep r).bits i = parity (absDiff (a i) (a (i+1))) := by
    simp only [sparseStep, h.2.2, parity_absDiff]
  refine ⟨?_, hc, hp⟩
  intro i
  unfold reconstruct
  by_cases hn : 1 < absDiff (a i) (a (i+1))
  · simp only [(hc i).2 hn, ↓reduceIte]
    simp [sparseStep, active_has_candidate r a h i hn, h.1]
  · have ha : (sparseStep r).active i = false := by
      cases he : (sparseStep r).active i
      · rfl
      · exact False.elim (hn ((hc i).1 he))
    simp only [ha, Bool.false_eq_true, ↓reduceIte, hp]
    have hb : absDiff (a i) (a (i+1)) = 0 ∨ absDiff (a i) (a (i+1)) = 1 := by omega
    rcases hb with hb | hb <;> simp [hb, bitNat, parity]

def sparseRun (a : Nat → Nat) : Nat → SparseRow
  | 0 => seed a
  | s+1 => sparseStep (sparseRun a s)

theorem sparseRun_exact (a : Nat → Nat) (s : Nat) :
    Represents (sparseRun a s) (row a s) := by
  induction s with
  | zero => exact seed_represents a
  | succ s ih => exact sparseStep_represents _ _ ih

/-- Clipping a last word in bit-function semantics, including multiples of 64. -/
def clippedBit (length word bit : Nat) (b : Nat → Bool) : Bool :=
  decide (bit < 64 ∧ 64*word+bit < length) && b (64*word+bit)

theorem partial_word_clip (length word bit : Nat) (b : Nat → Bool) :
    clippedBit length word bit b = true ↔
    bit < 64 ∧ 64*word+bit < length ∧ b (64*word+bit) = true := by
  simp [clippedBit, and_assoc]

theorem word_successor_index (word bit : Nat) (hb : bit < 64) :
    (if bit < 63 then 64*word+(bit+1) else 64*(word+1)) = 64*word+bit+1 := by
  split <;> omega

/-- The CUDA word expression moving the next input into the current bit. -/
def wordNext (lo hi : BitVec 64) : BitVec 64 :=
  (lo >>> 1) ||| (hi <<< 63)

theorem wordNext_bit (lo hi : BitVec 64) (bit : Nat) (hb : bit < 64) :
    (wordNext lo hi).getLsbD bit =
      (if bit < 63 then lo.getLsbD (bit+1) else hi.getLsbD 0) := by
  simp only [wordNext, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft]
  by_cases h : bit < 63
  · simp [h, show bit < 64 from hb, Nat.add_comm]
  · have he : bit = 63 := by omega
    subst bit
    simp

def wordCandidates (lo hi : BitVec 64) : BitVec 64 := lo ||| wordNext lo hi

theorem wordCandidates_bit (lo hi : BitVec 64) (bit : Nat) (hb : bit < 64) :
    (wordCandidates lo hi).getLsbD bit =
      (lo.getLsbD bit || (if bit < 63 then lo.getLsbD (bit+1) else hi.getLsbD 0)) := by
  simp only [wordCandidates, BitVec.getLsbD_or, wordNext_bit lo hi bit hb]

def wordParityStep (lo hi : BitVec 64) : BitVec 64 := lo ^^^ wordNext lo hi

theorem wordParityStep_bit (lo hi : BitVec 64) (bit : Nat) (hb : bit < 64) :
    (wordParityStep lo hi).getLsbD bit =
      (lo.getLsbD bit ^^ (if bit < 63 then lo.getLsbD (bit+1) else hi.getLsbD 0)) := by
  simp only [wordParityStep, BitVec.getLsbD_xor, wordNext_bit lo hi bit hb]

/-- CUDA's (1ULL << rbits)-1 mask; rbits=0 is handled by the no-mask branch. -/
def tailMask (rbits : Nat) : BitVec 64 :=
  if rbits = 0 then BitVec.allOnes 64 else (1#64 <<< rbits)-1#64

theorem tailMask_table : ∀ r : Fin 64, ∀ bit : Fin 64,
    (tailMask r.val).getLsbD bit.val = decide (r.val = 0 ∨ bit.val < r.val) := by decide

theorem clipWord_bit (word : BitVec 64) (rbits bit : Nat)
    (hr : rbits < 64) (hb : bit < 64) :
    (word &&& tailMask rbits).getLsbD bit =
      (word.getLsbD bit && decide (rbits = 0 ∨ bit < rbits)) := by
  rw [BitVec.getLsbD_and, tailMask_table ⟨rbits, hr⟩ ⟨bit, hb⟩]

/-- Four-word XOR realizes the 256-step jump under ordinary packed-bit semantics. -/
theorem packed_jump256 (a : Nat → Nat) (packed : Nat → BitVec 64)
    (hpacked : ∀ w bit, bit < 64 →
      (packed w).getLsbD bit = parity (a (64*w+bit)))
    (w bit : Nat) (hb : bit < 64) :
    ((packed w) ^^^ (packed (w+4))).getLsbD bit =
      parity (row a 256 (64*w+bit)) := by
  rw [BitVec.getLsbD_xor, hpacked w bit hb, hpacked (w+4) bit hb, parity_jump256]
  have hi : 64*(w+4)+bit = 64*w+bit+256 := by omega
  rw [hi]

theorem last_word_mask_domain (length bit : Nat) (hl : 0 < length) (hb : bit < 64) :
    (length % 64 = 0 ∨ bit < length % 64) ↔
      64*((length-1)/64)+bit < length := by omega

/-- The actual CUDA tail mask clips exactly the last valid word's partial domain. -/
theorem last_word_clipped (word : BitVec 64) (length bit : Nat)
    (hl : 0 < length) (hb : bit < 64) :
    (word &&& tailMask (length%64)).getLsbD bit =
      (word.getLsbD bit && decide (64*((length-1)/64)+bit < length)) := by
  rw [clipWord_bit word (length%64) bit (Nat.mod_lt _ (by decide)) hb]
  simp only [last_word_mask_domain length bit hl hb]

end Gilbreath.Phase2
