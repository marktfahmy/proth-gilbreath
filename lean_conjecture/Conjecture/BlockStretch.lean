import Conjecture.Extremal
import Conjecture.Obstructions

namespace Conjecture.BlockStretch

/-- Replace every site by a block of R equal sites. -/
def expand (a : Nat → Nat) (R i : Nat) : Nat := a (i / R)

private theorem pair (a : Nat → Nat) (k i : Nat) :
    d (expand a 2) (2*k) i = d a k (i/2) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ]
    simp only [d, ih]
    rw [show (i+1+1)/2 = i/2+1 by omega]
    by_cases e : (i+1)/2 = i/2
    · rw [e]
      simp [absDiff]
    · rw [show (i+1)/2 = i/2+1 by omega]
      simp [absDiff]

/-- At dyadic scale the evolution on constant blocks reproduces every
cell of the original triangle, with its full integer height. -/
theorem dyadic_stretch (a : Nat → Nat) (w k i : Nat) :
    d (expand a (2^w)) (2^w*k) i = d a k (i/2^w) := by
  induction w generalizing i with
  | zero =>
    have e : expand a 1 = a := by funext x; simp [expand]
    simp [e]
  | succ w ih =>
    have e : expand a (2^(w+1)) = expand (expand a (2^w)) 2 := by
      funext x
      simp only [expand, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 2]
    rw [e, Nat.pow_succ, Nat.mul_comm (2^w) 2, Nat.mul_assoc, pair, ih, Nat.div_div_eq_div_mul]

private theorem on_block (a : Nat → Nat) (R i j : Nat) (lo : R*i ≤ j)
    (hi : j < R*(i+1)) : expand a R j = a i := by
  have p : 0 < R := by
    rw [Nat.mul_succ] at hi
    omega
  have l : i ≤ j/R := (Nat.le_div_iff_mul_le p).mpr (by rwa [Nat.mul_comm])
  have h : j/R < i+1 := (Nat.div_lt_iff_lt_mul p).mpr (by rwa [Nat.mul_comm (i+1)])
  unfold expand
  rw [show j/R=i by omega]

/-- At the right end of each block the original edge height is visible
at every intermediate time. This part needs no dyadic hypothesis. -/
theorem edge_visible (a : Nat → Nat) (R i t : Nat) (fit : t < R) :
    d (expand a R) (t+1) (R*i+R-1) = d a 1 i := by
  induction t with
  | zero =>
    rw [d, d, d]
    change absDiff (expand a R _) (expand a R _) = absDiff (a i) (a (i+1))
    rw [on_block a R i _ (by omega) (by rw [Nat.mul_succ]; omega),
        on_block a R (i+1) _ (by rw [Nat.mul_succ]; omega)
          (by simp only [Nat.mul_succ]; omega)]
  | succ t ih =>
    have e : d (expand a R) (t+1) (R*i+R-1+1) = 0 := by
      apply Obstruction.constant_erosion (c := a (i+1))
      intro j l h
      apply on_block
      · rw [Nat.mul_succ]; omega
      · simp only [Nat.mul_succ]; omega
    rw [d, ih (by omega), e]
    simp [absDiff]

/-- A two-valued first row becomes a zero-or-spacing row after a
prescribed delay, with both original heights visible up to that time. -/
theorem delayed_palette (a : Nat → Nat) (w x y : Nat)
    (two : ∀ j, d a 1 j = x ∨ d a 1 j = y) (i : Nat) :
    d (expand a (2^w)) (2^w+1) i = 0 ∨
    d (expand a (2^w)) (2^w+1) i = absDiff x y := by
  have atScale (j : Nat) : d (expand a (2^w)) (2^w) j = d a 1 (j/2^w) := by
    simpa only [Nat.mul_one] using dyadic_stretch a w 1 j
  rw [d, atScale, atScale]
  rcases two (i/2^w) with l | l <;> rcases two ((i+1)/2^w) with r | r <;>
    rw [l,r] <;> unfold absDiff <;> omega

end Conjecture.BlockStretch
