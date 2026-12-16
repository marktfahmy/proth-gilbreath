import Conjecture.RootLyapunov

namespace Conjecture.RayTest
open RootLyapunov

def R (i : Nat) := d nthPrime (i+1) 0
def bit (j i : Nat) := h i j % 2
def visit (i : Nat) := if R i = 1 then 1 else 0
def excess (i : Nat) := h i 0 - 1

private theorem pay (r x : Nat) (pos : 1 ≤ r) :
    absDiff r (2*x) ≤ r + 2*(x-1) ∧
    (3 ≤ r → 1 ≤ x → absDiff r (2*x) + 2 ≤ r + 2*(x-1)) := by
  unfold absDiff
  omega

theorem pair (i : Nat) :
    bit 0 i + bit 0 (i+1) + bit 1 i + R (i+2) ≤
    R i + 2*visit i + 2*excess i + 2*excess (i+1) := by
  have odd : R i % 2 = 1 := prime_left_odd (by omega)
  have odd' : R (i+1) % 2 = 1 := prime_left_odd (by omega)
  have step : R (i+1) = absDiff (R i) (2*h i 0) := prime_left_step i
  have step' : R (i+2) = absDiff (R (i+1)) (2*h (i+1) 0) :=
    prime_left_step (i+1)
  have p := pay (R i) (h i 0) (by omega)
  have p' := pay (R (i+1)) (h (i+1) 0) (by omega)
  have e : h (i+1) 0 = absDiff (h i 0) (h i 1) := rfl
  have bound : bit 0 i + bit 0 (i+1) + bit 1 i ≤ 2 := by
    unfold bit
    unfold absDiff at e
    omega
  unfold visit excess
  split
  · omega
  · by_cases hx : h i 0 = 0
    · rw [hx] at step e
      unfold absDiff at step e
      by_cases hy : h (i+1) 0 = 0
      · unfold bit; omega
      · omega
    · omega

theorem twoRays (n : Nat) :
    sumRange (bit 0) 0 n + sumRange (bit 0) 1 n + sumRange (bit 1) 0 n +
      R n + R (n+1) ≤ R 0 + R 1 + 2*sumRange visit 0 n +
      2*sumRange excess 0 n + 2*sumRange excess 1 n := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    have p := pair n
    rw [show n+2=n+1+1 by omega] at p
    simp only [sumRange, Nat.zero_add, Nat.add_comm 1 n]
    omega

end Conjecture.RayTest
