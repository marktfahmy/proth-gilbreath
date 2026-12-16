import Conjecture.MovingFaces

namespace Conjecture.BendWeight
open ShiftMaskBudget ShiftMaskSum MovingFaces

-- Retain slack in the odd transition of the two-state potential.
def weight : Nat → Nat → Nat
  | 0, _ => 1
  | n+1, t => weight n (t/2) * if t%2=0 then 12 else 11

theorem potential_decay (n t : Nat) :
    4*(numerator n t).1+(numerator n t).2 ≤ 4*weight n t := by
  induction n generalizing t with
  | zero => simp [numerator,weight]
  | succ n ih =>
    have h := ih (t/2)
    simp only [numerator,weight]
    split <;> omega

theorem count_decay (n t d : Nat) (lt : t<2^n) :
    layer n t d * 6^n ≤ weight n t * 6^d := by
  have h := potential_decay n t
  have l : (numerator n t).1 ≤ weight n t := by omega
  have a := (coeff_weighted n t d).1
  rw [counts n t d lt] at a
  exact Nat.le_trans a (Nat.mul_le_mul_right _ l)

theorem formula (n t : Nat) :
    weight n t * 12^(ones n t) = 12^n * 11^(ones n t) := by
  induction n generalizing t with
  | zero => simp [ones,weight]
  | succ n ih =>
    have h := ih (t/2)
    by_cases e : t%2=0
    · simp only [ones,weight,e,Nat.add_zero,ite_true,Nat.pow_succ]
      rw [Nat.mul_right_comm, h]
      ac_rfl
    · simp only [ones,weight,show t%2=1 by omega,ite_false,Nat.one_ne_zero,Nat.pow_succ]
      calc
        _ = weight n (t/2)*12^ones n (t/2)*(11*12) := by ac_rfl
        _ = _ := by rw [h]; ac_rfl

end Conjecture.BendWeight
