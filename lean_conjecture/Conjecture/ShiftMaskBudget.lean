import Std
namespace Conjecture.ShiftMaskBudget

def numerator : Nat → Nat → Nat × Nat
  | 0, _ => (1,0)
  | n+1, t =>
    let p := numerator n (t/2)
    if t%2=0 then (12*p.1+p.2,8*p.2) else (8*p.1,12*p.1+p.2)

def coeff : Nat → Nat → Nat → Nat × Nat
  | 0, _, 0 => (1,0)
  | 0, _, _+1 => (0,0)
  | n+1, t, d =>
    let p := coeff n (t/2) d
    let q := if d=0 then (0,0) else coeff n (t/2) (d-1)
    if t%2=0 then (2*p.1+q.2,p.2+2*q.2) else (p.1+2*q.1,2*p.1+q.2)

theorem potential (n t : Nat) :
    3*(numerator n t).1+(numerator n t).2 ≤ 3*12^n := by
  induction n generalizing t with
  | zero => simp [numerator]
  | succ n ih =>
    have h := ih (t/2)
    simp only [numerator,Nat.pow_succ]
    split <;> omega

private theorem mul_six_right (a b : Nat) : a*(b*6)=6*(a*b) := by ac_rfl

theorem coeff_weighted (n t d : Nat) :
    (coeff n t d).1*6^n ≤ (numerator n t).1*6^d ∧
    (coeff n t d).2*6^n ≤ (numerator n t).2*6^d := by
  induction n generalizing t d with
  | zero => cases d <;> simp [coeff,numerator]
  | succ n ih =>
    cases d with
    | zero =>
      have h := ih (t/2) 0
      simp only [Nat.pow_zero,Nat.mul_one] at h
      have h₀ := Nat.mul_le_mul_left 12 h.1
      have h₁ := Nat.mul_le_mul_left 6 h.1
      have h₂ := Nat.mul_le_mul_left 6 h.2
      by_cases ht : t%2=0 <;>
        simp only [coeff,numerator,ht,ite_true,ite_false,Nat.pow_zero,Nat.mul_one,
          Nat.add_zero,Nat.mul_zero,Nat.pow_succ] <;>
        simp only [Nat.mul_assoc,mul_six_right] at * <;> omega
    | succ d =>
      have hp := ih (t/2) (d+1)
      have hl := ih (t/2) d
      have hc₆ := Nat.mul_le_mul_left 6 hp.1
      have hc₁₂ := Nat.mul_le_mul_left 12 hp.1
      have hv₆ := Nat.mul_le_mul_left 6 hp.2
      have hlc₁₂ := Nat.mul_le_mul_left 12 hl.1
      have hlv₆ := Nat.mul_le_mul_left 6 hl.2
      have hlv₁₂ := Nat.mul_le_mul_left 12 hl.2
      by_cases ht : t%2=0 <;>
        simp only [coeff,numerator,ht,ite_true,ite_false,Nat.add_eq_zero_iff,
          Nat.one_ne_zero,and_false,Nat.add_sub_cancel,Nat.pow_succ] <;>
        simp only [Nat.pow_succ,Nat.mul_add,Nat.add_mul,Nat.mul_assoc,mul_six_right] at * <;> omega

theorem numerator_le (n t : Nat) : (numerator n t).1 ≤ 12^n := by
  have h := potential n t
  omega

theorem numerator_components_le (n t : Nat) :
    (numerator n t).1 ≤ 12^n ∧ (numerator n t).2 ≤ 12^n := by
  induction n generalizing t with
  | zero => simp [numerator]
  | succ n ih =>
    have hi := ih (t/2)
    have hp := potential n (t/2)
    simp only [numerator,Nat.pow_succ]
    split <;> omega

theorem twelve_pow (n : Nat) : 12^n=2^n*6^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_succ,ih]
    change (2^n*6^n)*(2*6)=(2^n*2)*(6^n*6)
    ac_rfl

theorem coeff_bound (n t d : Nat) : (coeff n t d).1 ≤ 2^n*6^d := by
  have hw := (coeff_weighted n t d).1
  have hn := Nat.mul_le_mul_right (6^d) (numerator_le n t)
  have hh := Nat.le_trans hw hn
  have he : 12^n*6^d=(2^n*6^d)*6^n := by rw [twelve_pow]; ac_rfl
  rw [he] at hh
  exact Nat.le_of_mul_le_mul_right hh (Nat.pow_pos (by decide))

theorem coeff_previous_bound (n t d : Nat) : (coeff n t d).2 ≤ 2^n*6^d := by
  have hw := (coeff_weighted n t d).2
  have hn := Nat.mul_le_mul_right (6^d) (numerator_components_le n t).2
  have hh := Nat.le_trans hw hn
  have he : 12^n*6^d=(2^n*6^d)*6^n := by rw [twelve_pow]; ac_rfl
  rw [he] at hh
  exact Nat.le_of_mul_le_mul_right hh (Nat.pow_pos (by decide))

end Conjecture.ShiftMaskBudget
