import Conjecture.Edge
import Conjecture.Obstructions

namespace Conjecture

/-- Its low bit distinguishes the two odd residue classes modulo four. -/
def primeColor (i : Nat) : Nat := nthPrime (i+1) / 2

theorem halfGap_color (i : Nat) :
    h1 i % 2 = (primeColor i % 2 + primeColor (i+1) % 2) % 2 := by
  have ho := prime_tail_odd i
  have hn := prime_tail_odd (i+1)
  have hlt := nthPrime_lt_succ (i+1)
  unfold h1 primeColor
  change nthPrime (i+2) % 2 = 1 at hn
  change nthPrime (i+1) < nthPrime (i+2) at hlt
  change ((nthPrime (i+2) - nthPrime (i+1))/2)%2 = ((nthPrime (i+1)/2)%2 + (nthPrime (i+2)/2)%2)%2
  omega

theorem halfRow_color (s i : Nat) :
    h s i % 2 = bitRow primeColor (s+1) i := by
  induction s generalizing i with
  | zero => exact halfGap_color i
  | succ s ih =>
    change absDiff (h s i) (h s (i+1)) % 2 = _
    rw [absDiff_bit, ih, ih]
    rfl

theorem mersenne_halfRow_bit (m i : Nat) :
    h (2^m-1) i % 2 = (primeColor i % 2 + primeColor (i+2^m) % 2) % 2 := by
  have hp : 0 < 2^m := Nat.pow_pos (by decide)
  rw [halfRow_color, show 2^m-1+1 = 2^m by omega, bitRow_exact]
  simpa only [Nat.zero_add, d] using frobenius_jump primeColor m 0 i

/-- The positive representative with the same low bit as the true half-gap,
chosen in the interval [1,2]. -/
def smallColorGap (i : Nat) : Nat := if h1 i % 2 = 1 then 1 else 2

theorem smallColorGap_spec (i : Nat) :
    1 ≤ smallColorGap i ∧ smallColorGap i ≤ 2 ∧ smallColorGap i % 2 = h1 i % 2 := by
  unfold smallColorGap
  split <;> omega

theorem smallColorGap_binary (s i : Nat) : d smallColorGap (s+1) i ≤ 1 := by
  induction s generalizing i with
  | zero =>
    have := smallColorGap_spec i
    have := smallColorGap_spec (i+1)
    change absDiff (smallColorGap i) (smallColorGap (i+1)) ≤ 1
    unfold absDiff
    omega
  | succ s ih =>
    have := ih i
    have := ih (i+1)
    change absDiff (d smallColorGap (s+1) i) (d smallColorGap (s+1) (i+1)) ≤ 1
    unfold absDiff
    omega

theorem safe_mod_four_model :
    (∀ i, Obstruction.liftGap smallColorGap i % 4 = nthPrime i % 4) ∧
    (∀ i, Obstruction.liftGap smallColorGap i < Obstruction.liftGap smallColorGap (i+1)) ∧
    (∀ k, 1 ≤ k → d (Obstruction.liftGap smallColorGap) k 0 = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    cases i with
    | zero => rw [nthPrime_zero]; rfl
    | succ i =>
      induction i with
      | zero => rw [nthPrime_one]; rfl
      | succ i ih =>
        have ho := prime_tail_odd i
        have hn := prime_tail_odd (i+1)
        have hlt := nthPrime_lt_succ (i+1)
        have hp := (smallColorGap_spec i).2.2
        unfold h1 at hp
        change nthPrime (i+1) < nthPrime (i+2) at hlt
        change nthPrime (i+2) % 2 = 1 at hn
        change (Obstruction.liftGap smallColorGap (i+1) + 2*smallColorGap i) % 4 =
          nthPrime (i+2) % 4
        omega
  · intro i
    cases i with
    | zero => decide
    | succ i =>
      have := (smallColorGap_spec i).1
      change _ < Obstruction.liftGap smallColorGap (i+1) + 2*smallColorGap i
      omega
  · intro k hk
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    apply Obstruction.liftGap_good_prefix
    intro t _
    cases t with
    | zero =>
      change smallColorGap 0 ≤ 1
      simp [smallColorGap, first_half_gaps.1]
    | succ t => exact smallColorGap_binary t 0

end Conjecture
