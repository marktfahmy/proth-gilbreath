import Gilbreath.Triangle

/-! Exact IEEE binary16 bit patterns for the integer domain used by Phase 2.
This models the format, not CUDA instructions or their compilation. -/
namespace Gilbreath.Binary16

/-- Exponent of the leading bit, computed by an explicit finite decision tree. -/
def leading (n : Nat) : Nat :=
  if n < 2 then 0 else if n < 4 then 1 else if n < 8 then 2 else
  if n < 16 then 3 else if n < 32 then 4 else if n < 64 then 5 else
  if n < 128 then 6 else if n < 256 then 7 else if n < 512 then 8 else
  if n < 1024 then 9 else if n < 2048 then 10 else 11

/-- Raw signless half bits. On 0..2048 this is exact round-to-nearest encoding. -/
def encodeMagnitude (n : Nat) : Nat :=
  if n = 0 then 0 else
    let e := leading n
    (e + 15) * 1024 + (n - 2^e) * 1024 / 2^e

/-- Raw half word, including either sign of zero. -/
def encode (negative : Bool) (n : Nat) : Nat :=
  (if negative then 32768 else 0) + encodeMagnitude n

def exponent (bits : Nat) : Nat := bits / 1024 % 32
def fraction (bits : Nat) : Nat := bits % 1024

/-- Exact rational format semantics, represented by numerator with denominator 2^24.
Exponent 31 is deliberately excluded from the finite domain below. -/
def scaledMagnitude (bits : Nat) : Nat :=
  let e := exponent bits
  if e = 0 then fraction bits else (1024 + fraction bits) * 2^(e-1)

def decodeInteger (bits : Nat) : Int :=
  let m : Int := Int.ofNat (scaledMagnitude bits / 2^24)
  if bits / 32768 % 2 = 1 then -m else m

def bit14 (bits : Nat) : Bool := bits / 16384 % 2 == 1

set_option maxRecDepth 10000
set_option maxHeartbeats 0

/-- A finite proof evaluated directly by the Lean kernel using `decide`. -/
theorem magnitude_table : ∀ n : Fin 2049,
    encodeMagnitude n.val < 32768 ∧
    exponent (encodeMagnitude n.val) < 31 ∧
    scaledMagnitude (encodeMagnitude n.val) = n.val * 2^24 ∧
    (bit14 (encodeMagnitude n.val) = true ↔ 2 ≤ n.val) := by decide

theorem signed_table : ∀ s : Bool, ∀ n : Fin 2049,
    encode s n.val < 65536 ∧
    scaledMagnitude (encode s n.val) = n.val * 2^24 ∧
    decodeInteger (encode s n.val) = (if s then -(Int.ofNat n.val) else Int.ofNat n.val) ∧
    (bit14 (encode s n.val) = true ↔ 2 ≤ n.val) := by decide

theorem integer_roundtrip (s : Bool) (n : Nat) (hn : n ≤ 2048) :
    decodeInteger (encode s n) = (if s then -(Int.ofNat n) else Int.ofNat n) :=
  (signed_table s ⟨n, by omega⟩).2.2.1

theorem bit14_iff (s : Bool) (n : Nat) (hn : n ≤ 2048) :
    bit14 (encode s n) = true ↔ 2 ≤ n :=
  (signed_table s ⟨n, by omega⟩).2.2.2

theorem positive_zero : encode false 0 = 0 ∧ decodeInteger 0 = 0 := by decide
theorem negative_zero : encode true 0 = 32768 ∧ decodeInteger 32768 = 0 := by decide

/-- Subtracting absolute integer values remains in the exactly representable domain. -/
theorem signed_difference_bounds (a b : Nat) (ha : a ≤ 2048) (hb : b ≤ 2048) :
    (a : Int) - (b : Int) ≤ 2048 ∧ -2048 ≤ (a : Int) - (b : Int) := by omega

theorem encode_finite (s : Bool) (n : Nat) (hn : n ≤ 2048) :
    exponent (encode s n) < 31 := by
  have hm := (magnitude_table ⟨n, by omega⟩).2.1
  cases s
  · simpa [encode] using hm
  · change (32768 + encodeMagnitude n) / 1024 % 32 < 31
    have he : (32768 + encodeMagnitude n) / 1024 = 32 + encodeMagnitude n / 1024 :=
      Nat.mul_add_div (by decide : 1024 > 0) 32 (encodeMagnitude n)
    rw [he]
    simpa [Nat.add_mod, exponent] using hm

/-- Raw bit14 is the high exponent bit, independent of sign. -/
theorem raw_bit14_exponent (bits : Fin 65536) :
    bit14 bits.val = true ↔ 16 ≤ exponent bits.val := by
  simp only [bit14, beq_iff_eq]
  unfold exponent
  have hb := bits.isLt
  omega

/-- Valid for every finite half, including fractional values and signed zeros. -/
theorem finite_raw_bit14_table (bits : Fin 65536) (hf : exponent bits.val < 31) :
    bit14 bits.val = true ↔ 2*2^24 ≤ scaledMagnitude bits.val := by
  rw [raw_bit14_exponent]
  have hfrac : fraction bits.val < 1024 := Nat.mod_lt _ (by decide)
  have he : exponent bits.val = 0 ∨ exponent bits.val = 1 ∨ exponent bits.val = 2 ∨ exponent bits.val = 3 ∨ exponent bits.val = 4 ∨ exponent bits.val = 5 ∨ exponent bits.val = 6 ∨ exponent bits.val = 7 ∨ exponent bits.val = 8 ∨ exponent bits.val = 9 ∨ exponent bits.val = 10 ∨ exponent bits.val = 11 ∨ exponent bits.val = 12 ∨ exponent bits.val = 13 ∨ exponent bits.val = 14 ∨ exponent bits.val = 15 ∨ exponent bits.val = 16 ∨ exponent bits.val = 17 ∨ exponent bits.val = 18 ∨ exponent bits.val = 19 ∨ exponent bits.val = 20 ∨ exponent bits.val = 21 ∨ exponent bits.val = 22 ∨ exponent bits.val = 23 ∨ exponent bits.val = 24 ∨ exponent bits.val = 25 ∨ exponent bits.val = 26 ∨ exponent bits.val = 27 ∨ exponent bits.val = 28 ∨ exponent bits.val = 29 ∨ exponent bits.val = 30 := by omega
  rcases he with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24 | h25 | h26 | h27 | h28 | h29 | h30
  · simp [scaledMagnitude, h0, Nat.pow_succ]
    omega
  · simp [scaledMagnitude, h1, Nat.pow_succ]
    omega
  · simp [scaledMagnitude, h2, Nat.pow_succ]
    omega
  · simp [scaledMagnitude, h3, Nat.pow_succ]
    omega
  · simp [scaledMagnitude, h4, Nat.pow_succ]
    omega
  · simp [scaledMagnitude, h5, Nat.pow_succ]
    omega
  · simp [scaledMagnitude, h6, Nat.pow_succ]
    omega
  · simp [scaledMagnitude, h7, Nat.pow_succ]
    omega
  · simp [scaledMagnitude, h8, Nat.pow_succ]
    omega
  · simp [scaledMagnitude, h9, Nat.pow_succ]
    omega
  · simp [scaledMagnitude, h10, Nat.pow_succ]
    omega
  · simp [scaledMagnitude, h11, Nat.pow_succ]
    omega
  · simp [scaledMagnitude, h12, Nat.pow_succ]
    omega
  · simp [scaledMagnitude, h13, Nat.pow_succ]
    omega
  · simp [scaledMagnitude, h14, Nat.pow_succ]
    omega
  · simp [scaledMagnitude, h15, Nat.pow_succ]
    omega
  · simp [scaledMagnitude, h16, Nat.pow_succ]
    omega
  · simp [scaledMagnitude, h17, Nat.pow_succ]
    omega
  · simp [scaledMagnitude, h18, Nat.pow_succ]
    omega
  · simp [scaledMagnitude, h19, Nat.pow_succ]
    omega
  · simp [scaledMagnitude, h20, Nat.pow_succ]
    omega
  · simp [scaledMagnitude, h21, Nat.pow_succ]
    omega
  · simp [scaledMagnitude, h22, Nat.pow_succ]
    omega
  · simp [scaledMagnitude, h23, Nat.pow_succ]
    omega
  · simp [scaledMagnitude, h24, Nat.pow_succ]
    omega
  · simp [scaledMagnitude, h25, Nat.pow_succ]
    omega
  · simp [scaledMagnitude, h26, Nat.pow_succ]
    omega
  · simp [scaledMagnitude, h27, Nat.pow_succ]
    omega
  · simp [scaledMagnitude, h28, Nat.pow_succ]
    omega
  · simp [scaledMagnitude, h29, Nat.pow_succ]
    omega
  · simp [scaledMagnitude, h30, Nat.pow_succ]
    omega

def lowbitFromMagnitude (m : Nat) : Nat :=
  if 1024*2^24 ≤ m then m / 2^24 % 2 else 0

/-- The low bit is determined by magnitude for finite integral values in range. -/
theorem finite_integer_lowbit_table (bits : Fin 65536) (hf : exponent bits.val < 31)
    (hd : scaledMagnitude bits.val % 2^24 = 0)
    (hb : scaledMagnitude bits.val ≤ 2048*2^24) :
    bits.val % 2 = lowbitFromMagnitude (scaledMagnitude bits.val) := by
  have hfrac : fraction bits.val < 1024 := Nat.mod_lt _ (by decide)
  have hlow : bits.val % 2 = fraction bits.val % 2 := by unfold fraction; omega
  rw [hlow]
  have he : exponent bits.val = 0 ∨ exponent bits.val = 1 ∨ exponent bits.val = 2 ∨ exponent bits.val = 3 ∨ exponent bits.val = 4 ∨ exponent bits.val = 5 ∨ exponent bits.val = 6 ∨ exponent bits.val = 7 ∨ exponent bits.val = 8 ∨ exponent bits.val = 9 ∨ exponent bits.val = 10 ∨ exponent bits.val = 11 ∨ exponent bits.val = 12 ∨ exponent bits.val = 13 ∨ exponent bits.val = 14 ∨ exponent bits.val = 15 ∨ exponent bits.val = 16 ∨ exponent bits.val = 17 ∨ exponent bits.val = 18 ∨ exponent bits.val = 19 ∨ exponent bits.val = 20 ∨ exponent bits.val = 21 ∨ exponent bits.val = 22 ∨ exponent bits.val = 23 ∨ exponent bits.val = 24 ∨ exponent bits.val = 25 ∨ exponent bits.val = 26 ∨ exponent bits.val = 27 ∨ exponent bits.val = 28 ∨ exponent bits.val = 29 ∨ exponent bits.val = 30 := by omega
  rcases he with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24 | h25 | h26 | h27 | h28 | h29 | h30
  · simp [scaledMagnitude, h0, lowbitFromMagnitude, Nat.pow_succ] at hd hb ⊢
    first | omega | (split <;> omega)
  · simp [scaledMagnitude, h1, lowbitFromMagnitude, Nat.pow_succ] at hd hb ⊢
    first | omega | (split <;> omega)
  · simp [scaledMagnitude, h2, lowbitFromMagnitude, Nat.pow_succ] at hd hb ⊢
    first | omega | (split <;> omega)
  · simp [scaledMagnitude, h3, lowbitFromMagnitude, Nat.pow_succ] at hd hb ⊢
    first | omega | (split <;> omega)
  · simp [scaledMagnitude, h4, lowbitFromMagnitude, Nat.pow_succ] at hd hb ⊢
    first | omega | (split <;> omega)
  · simp [scaledMagnitude, h5, lowbitFromMagnitude, Nat.pow_succ] at hd hb ⊢
    first | omega | (split <;> omega)
  · simp [scaledMagnitude, h6, lowbitFromMagnitude, Nat.pow_succ] at hd hb ⊢
    first | omega | (split <;> omega)
  · simp [scaledMagnitude, h7, lowbitFromMagnitude, Nat.pow_succ] at hd hb ⊢
    first | omega | (split <;> omega)
  · simp [scaledMagnitude, h8, lowbitFromMagnitude, Nat.pow_succ] at hd hb ⊢
    first | omega | (split <;> omega)
  · simp [scaledMagnitude, h9, lowbitFromMagnitude, Nat.pow_succ] at hd hb ⊢
    first | omega | (split <;> omega)
  · simp [scaledMagnitude, h10, lowbitFromMagnitude, Nat.pow_succ] at hd hb ⊢
    first | omega | (split <;> omega)
  · simp [scaledMagnitude, h11, lowbitFromMagnitude, Nat.pow_succ] at hd hb ⊢
    first | omega | (split <;> omega)
  · simp [scaledMagnitude, h12, lowbitFromMagnitude, Nat.pow_succ] at hd hb ⊢
    first | omega | (split <;> omega)
  · simp [scaledMagnitude, h13, lowbitFromMagnitude, Nat.pow_succ] at hd hb ⊢
    first | omega | (split <;> omega)
  · simp [scaledMagnitude, h14, lowbitFromMagnitude, Nat.pow_succ] at hd hb ⊢
    first | omega | (split <;> omega)
  · simp [scaledMagnitude, h15, lowbitFromMagnitude, Nat.pow_succ] at hd hb ⊢
    first | omega | (split <;> omega)
  · simp [scaledMagnitude, h16, lowbitFromMagnitude, Nat.pow_succ] at hd hb ⊢
    first | omega | (split <;> omega)
  · simp [scaledMagnitude, h17, lowbitFromMagnitude, Nat.pow_succ] at hd hb ⊢
    first | omega | (split <;> omega)
  · simp [scaledMagnitude, h18, lowbitFromMagnitude, Nat.pow_succ] at hd hb ⊢
    first | omega | (split <;> omega)
  · simp [scaledMagnitude, h19, lowbitFromMagnitude, Nat.pow_succ] at hd hb ⊢
    first | omega | (split <;> omega)
  · simp [scaledMagnitude, h20, lowbitFromMagnitude, Nat.pow_succ] at hd hb ⊢
    first | omega | (split <;> omega)
  · simp [scaledMagnitude, h21, lowbitFromMagnitude, Nat.pow_succ] at hd hb ⊢
    first | omega | (split <;> omega)
  · simp [scaledMagnitude, h22, lowbitFromMagnitude, Nat.pow_succ] at hd hb ⊢
    first | omega | (split <;> omega)
  · simp [scaledMagnitude, h23, lowbitFromMagnitude, Nat.pow_succ] at hd hb ⊢
    first | omega | (split <;> omega)
  · simp [scaledMagnitude, h24, lowbitFromMagnitude, Nat.pow_succ] at hd hb ⊢
    first | omega | (split <;> omega)
  · simp [scaledMagnitude, h25, lowbitFromMagnitude, Nat.pow_succ] at hd hb ⊢
    first | omega | (split <;> omega)
  · simp [scaledMagnitude, h26, lowbitFromMagnitude, Nat.pow_succ] at hd hb ⊢
    first | omega | (split <;> omega)
  · simp [scaledMagnitude, h27, lowbitFromMagnitude, Nat.pow_succ] at hd hb ⊢
    first | omega | (split <;> omega)
  · simp [scaledMagnitude, h28, lowbitFromMagnitude, Nat.pow_succ] at hd hb ⊢
    first | omega | (split <;> omega)
  · simp [scaledMagnitude, h29, lowbitFromMagnitude, Nat.pow_succ] at hd hb ⊢
    first | omega | (split <;> omega)
  · simp [scaledMagnitude, h30, lowbitFromMagnitude, Nat.pow_succ] at hd hb ⊢
    first | omega | (split <;> omega)

/-- The signed recurrence used before taking magnitudes. -/
def signedRow (a : Nat → Nat) : Nat → Nat → Int
  | 0, i => Int.ofNat (a i)
  | s+1, i => Int.ofNat ((signedRow a s i).natAbs) -
      Int.ofNat ((signedRow a s (i+1)).natAbs)

theorem natAbs_sub_nat (a b : Nat) :
    ((a : Int)-(b : Int)).natAbs = absDiff a b := by
  unfold absDiff
  by_cases h : b ≤ a
  · have hh := Int.natAbs_of_nonneg (show 0 ≤ (a : Int)-(b : Int) by omega)
    omega
  · have hh := Int.ofNat_natAbs_of_nonpos (show (a : Int)-(b : Int) ≤ 0 by omega)
    omega

theorem signedRow_magnitude (a : Nat → Nat) (s i : Nat) :
    (signedRow a s i).natAbs = row a s i := by
  induction s generalizing i with
  | zero => rfl
  | succ s ih =>
    change ((Int.ofNat ((signedRow a s i).natAbs)) -
      Int.ofNat ((signedRow a s (i+1)).natAbs)).natAbs = _
    rw [ih, ih]
    exact natAbs_sub_nat _ _

theorem row_bounded (a : Nat → Nat) (bound s i : Nat)
    (ha : ∀ j, a j ≤ bound) : row a s i ≤ bound := by
  induction s generalizing i with
  | zero => exact ha i
  | succ s ih =>
    have h₁ := ih i
    have h₂ := ih (i+1)
    change absDiff _ _ ≤ _
    unfold absDiff
    omega

/-- All signed recurrence magnitudes have exact binary16 integer encodings.
CUDA hsub2/habs2 realization of this recurrence is a separate refinement task. -/
theorem signedRow_representable (a : Nat → Nat) (ha : ∀ j, a j ≤ 2048)
    (s i : Nat) (negative : Bool) :
    decodeInteger (encode negative (signedRow a s i).natAbs) =
      (if negative then -(Int.ofNat (row a s i)) else Int.ofNat (row a s i)) := by
  rw [signedRow_magnitude]
  exact integer_roundtrip negative _ (row_bounded a 2048 s i ha)

/-- Signed exact format semantics, in units of 2⁻²⁴. -/
def scaledValue (bits : Nat) : Int :=
  if bits / 32768 % 2 = 1 then -(Int.ofNat (scaledMagnitude bits))
  else Int.ofNat (scaledMagnitude bits)

/-- Absolute error in the common integer scale; this avoids real arithmetic. -/
def error (target : Int) (bits : Nat) : Nat := (scaledValue bits - target).natAbs

/-- IEEE round-to-nearest, ties-to-even on the finite binary16 format.
The comparison includes subnormals and both signed zeros. Exceptional overflow and
NaN inputs are outside the Phase 2 integer domain. -/
def RoundsNearestEven (target : Int) (bits : Fin 65536) : Prop :=
  exponent bits.val < 31 ∧
  (∀ other : Fin 65536, exponent other.val < 31 →
    error target bits.val ≤ error target other.val) ∧
  (∀ other : Fin 65536, exponent other.val < 31 →
    error target bits.val = error target other.val →
    bits.val % 2 = 0 ∨ other.val % 2 = 1)

theorem exact_scaled_table : ∀ s : Bool, ∀ n : Fin 2049,
    scaledValue (encode s n.val) =
      (if s then -(Int.ofNat n.val * 2^24) else Int.ofNat n.val * 2^24) := by decide

theorem encoding_zero_error (s : Bool) (n : Nat) (hn : n ≤ 2048) :
    error (if s then -(Int.ofNat n * 2^24) else Int.ofNat n * 2^24) (encode s n) = 0 := by
  unfold error
  rw [exact_scaled_table s ⟨n, by omega⟩]
  simp

/-- Correct RNE arithmetic preserves any exact representable result, including zero.
This is a consequence of the specified rounding relation, not an assumption of
arithmetic exactness or a claim that CUDA has been formally linked to that relation. -/
theorem rne_preserves_exact (target : Int) (output exact : Fin 65536)
    (hout : RoundsNearestEven target output)
    (hfinite : exponent exact.val < 31)
    (hexact : scaledValue exact.val = target) :
    scaledValue output.val = target := by
  have h := hout.2.1 exact hfinite
  have hz : error target exact.val = 0 := by simp [error, hexact]
  rw [hz] at h
  have he : (scaledValue output.val - target).natAbs = 0 := by
    change error target output.val = 0
    omega
  have he' := Int.natAbs_eq_zero.mp he
  omega

theorem rne_integer_exact (s : Bool) (n : Nat) (hn : n ≤ 2048)
    (output : Fin 65536)
    (hout : RoundsNearestEven
      (if s then -(Int.ofNat n * 2^24) else Int.ofNat n * 2^24) output) :
    scaledValue output.val =
      (if s then -(Int.ofNat n * 2^24) else Int.ofNat n * 2^24) := by
  let exact : Fin 65536 := ⟨encode s n, (signed_table s ⟨n, by omega⟩).1⟩
  apply rne_preserves_exact _ output exact hout
  · exact encode_finite s n hn
  · exact exact_scaled_table s ⟨n, by omega⟩

theorem natAbs_scaledValue (bits : Nat) :
    (scaledValue bits).natAbs = scaledMagnitude bits := by
  unfold scaledValue
  split <;> simp

/-- Exact integer encodings actually satisfy the specified ties-even relation. -/
theorem encoding_is_rne (s : Bool) (n : Nat) (hn : n ≤ 2048) :
    RoundsNearestEven
      (if s then -(Int.ofNat n * 2^24) else Int.ofNat n * 2^24)
      ⟨encode s n, (signed_table s ⟨n, by omega⟩).1⟩ := by
  let target := if s then -(Int.ofNat n * 2^24) else Int.ofNat n * 2^24
  have hx : scaledMagnitude (encode s n) = n*2^24 := (signed_table s ⟨n, by omega⟩).2.1
  have hdiv : scaledMagnitude (encode s n) % 2^24 = 0 := by simp [hx]
  have hbound : scaledMagnitude (encode s n) ≤ 2048*2^24 := by rw [hx]; omega
  have hfin := encode_finite s n hn
  refine ⟨hfin, ?_, ?_⟩
  · intro other _
    rw [encoding_zero_error s n hn]
    exact Nat.zero_le _
  · intro other hf he
    rw [encoding_zero_error s n hn] at he
    have hz : scaledValue other.val = target := by
      have hz' : (scaledValue other.val - target).natAbs = 0 := he.symm
      have hz'' := Int.natAbs_eq_zero.mp hz'
      omega
    have heq : scaledValue other.val = scaledValue (encode s n) := by
      rw [exact_scaled_table s ⟨n, by omega⟩]
      exact hz
    have hmag : scaledMagnitude other.val = scaledMagnitude (encode s n) := by
      simpa only [natAbs_scaledValue] using congrArg Int.natAbs heq
    have hxbit := finite_integer_lowbit_table
      ⟨encode s n, (signed_table s ⟨n, by omega⟩).1⟩ hfin hdiv hbound
    have hybit := finite_integer_lowbit_table other hf
      (by rw [hmag]; exact hdiv) (by rw [hmag]; exact hbound)
    have hsame : encode s n % 2 = other.val % 2 := by
      rw [hxbit, hybit, hmag]
    by_cases hb : encode s n % 2 = 0
    · exact Or.inl hb
    · exact Or.inr (by have hh := Nat.mod_lt (encode s n) (by decide : 0 < 2); omega)

/-- Correct rounding preserves every signed integer in the entire recurrence range. -/
theorem rne_bounded_integer_exact (z : Int) (hlo : -2048 ≤ z) (hhi : z ≤ 2048)
    (output : Fin 65536) (hout : RoundsNearestEven (z * 2^24) output) :
    scaledValue output.val = z * 2^24 := by
  by_cases hz : 0 ≤ z
  · have he : Int.ofNat z.natAbs = z := Int.natAbs_of_nonneg hz
    have hn : z.natAbs ≤ 2048 := by omega
    have h := rne_integer_exact false z.natAbs hn output
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [he] at h
    exact h hout
  · have he : Int.ofNat z.natAbs = -z := Int.ofNat_natAbs_of_nonpos (by omega)
    have hn : z.natAbs ≤ 2048 := by omega
    have h := rne_integer_exact true z.natAbs hn output
    simp only [↓reduceIte] at h
    rw [he, Int.neg_mul, Int.neg_neg] at h
    exact h hout

/-- Subtraction of two bounded nonnegative magnitudes has an exact RNE result. -/
theorem rne_magnitude_subtraction (a b : Nat) (ha : a ≤ 2048) (hb : b ≤ 2048)
    (output : Fin 65536)
    (hout : RoundsNearestEven (((a : Int)-(b : Int))*2^24) output) :
    scaledValue output.val = ((a : Int)-(b : Int))*2^24 := by
  have h := signed_difference_bounds a b ha hb
  exact rne_bounded_integer_exact _ h.2 h.1 output hout

/-- A correct finite rounding result can be screened using its actual raw bit14. -/
theorem rne_raw_screen (z : Int) (hlo : -2048 ≤ z) (hhi : z ≤ 2048)
    (output : Fin 65536) (hout : RoundsNearestEven (z*2^24) output) :
    bit14 output.val = true ↔ 2 ≤ z.natAbs := by
  have he := rne_bounded_integer_exact z hlo hhi output hout
  have habs := congrArg Int.natAbs he
  rw [natAbs_scaledValue, Int.natAbs_mul] at habs
  change scaledMagnitude output.val = z.natAbs * 16777216 at habs
  rw [finite_raw_bit14_table output hout.1, habs]
  change 33554432 ≤ z.natAbs * 16777216 ↔ 2 ≤ z.natAbs
  omega

/-- Semantic sequential half-word trace. Linking CUDA register/shuffle operations to
this explicit rounding relation is deliberately a separate refinement obligation. -/
def RneTrace (a : Nat → Nat) (words : Nat → Nat → Fin 65536) : Prop :=
  (∀ i, scaledValue (words 0 i).val = Int.ofNat (a i)*2^24) ∧
  (∀ s i, RoundsNearestEven
    (Int.ofNat (scaledValue (words s i).val).natAbs -
      Int.ofNat (scaledValue (words s (i+1)).val).natAbs) (words (s+1) i))

theorem signedRow_bounds (a : Nat → Nat) (ha : ∀ j, a j ≤ 2048) (s i : Nat) :
    -2048 ≤ signedRow a s i ∧ signedRow a s i ≤ 2048 := by
  have hb : (signedRow a s i).natAbs ≤ 2048 := by
    rw [signedRow_magnitude]
    exact row_bounded a 2048 s i ha
  by_cases hz : 0 ≤ signedRow a s i
  · have hh := Int.natAbs_of_nonneg hz
    omega
  · have hh := Int.ofNat_natAbs_of_nonpos (show signedRow a s i ≤ 0 by omega)
    omega

/-- The whole bounded arithmetic trace is exact, including noncanonical signed zeros. -/
theorem rneTrace_exact (a : Nat → Nat) (ha : ∀ j, a j ≤ 2048)
    (words : Nat → Nat → Fin 65536) (hw : RneTrace a words) (s i : Nat) :
    scaledValue (words s i).val = signedRow a s i * 2^24 := by
  induction s generalizing i with
  | zero => exact hw.1 i
  | succ s ih =>
    have hr := hw.2 s i
    have ht : (Int.ofNat (scaledValue (words s i).val).natAbs -
        Int.ofNat (scaledValue (words s (i+1)).val).natAbs) =
        signedRow a (s+1) i * 2^24 := by
      rw [ih i, ih (i+1)]
      simp only [Int.natAbs_mul, signedRow, Int.sub_mul]
      rfl
    rw [ht] at hr
    have hb := signedRow_bounds a ha (s+1) i
    exact rne_bounded_integer_exact _ hb.1 hb.2 _ hr

/-- The exact mathematical screening fact for a trace satisfying finite RNE semantics. -/
theorem rneTrace_bit14 (a : Nat → Nat) (ha : ∀ j, a j ≤ 2048)
    (words : Nat → Nat → Fin 65536) (hw : RneTrace a words) (s i : Nat)
    (hf : exponent (words s i).val < 31) :
    bit14 (words s i).val = true ↔ 2 ≤ row a s i := by
  have he := congrArg Int.natAbs (rneTrace_exact a ha words hw s i)
  rw [natAbs_scaledValue, Int.natAbs_mul, signedRow_magnitude] at he
  change scaledMagnitude (words s i).val = row a s i * 16777216 at he
  rw [finite_raw_bit14_table (words s i) hf, he]
  change 33554432 ≤ row a s i * 16777216 ↔ 2 ≤ row a s i
  omega

end Gilbreath.Binary16
