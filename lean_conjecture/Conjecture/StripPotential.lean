import Conjecture.RootLyapunov

namespace Conjecture.StripPotential
open RootLyapunov

-- The index is distance to the left from the driving column J.
def load (J t i : Nat) := if i ≤ J then h t (J-i) - 1 else rootExcess t

def peak (J t : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => max (peak J t i) (load J t (i+1))

def stock (J t : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => stock J t i + peak J t (i+1)

def F (J t : Nat) := stock J t (J+1)

theorem cell_step (J t i : Nat) (hi : i ≤ J) :
    load J (t+1) (i+1) ≤ max (load J t (i+1)) (load J t i) ∧
    (0 < load J t (i+1) → load J t i = 0 → 0 < h t (J-i) →
       load J (t+1) (i+1) < load J t (i+1)) := by
  by_cases l : i < J
  · have dstep : h (t+1) (J-(i+1)) = absDiff (h t (J-(i+1))) (h t (J-i)) := by
      rw [show h (t+1) (J-(i+1)) = absDiff (h t (J-(i+1))) (h t (J-(i+1)+1)) from rfl,
        show J-(i+1)+1=J-i by omega]
    simp only [load, ite_eq_left hi, ite_eq_left (show i+1 ≤ J by omega)]
    unfold absDiff at dstep
    omega
  · have eq : i=J := by omega
    subst i
    simp only [load, ite_eq_right (show ¬ J+1 ≤ J by omega),ite_eq_left (Nat.le_refl J),
      Nat.sub_self,rootExcess_step]
    omega

theorem peak_step (J t i : Nat) (hi : i ≤ J+1) :
    peak J (t+1) i ≤ max (peak J t i) (h t J - 1) := by
  induction i with
  | zero => simp [peak]
  | succ i ih =>
    have hp := ih (by omega)
    have hl := (cell_step J t i (by omega)).1
    have h0 : load J t i ≤ max (peak J t i) (h t J-1) := by
      cases i with
      | zero => simp [load]; omega
      | succ i => rw [peak]; omega
    simp only [peak]
    omega

def cap (J A n Q : Nat) := ∀ t, A ≤ t → t < A+n → h t J - 1 ≤ Q

theorem peak_bound (J A n Q i : Nat) (hi : i ≤ J+1) (hc : cap J A n Q) :
    peak J (A+n) i ≤ max (peak J A i) Q := by
  induction n with
  | zero => simp; omega
  | succ n ih =>
    have a := ih (by intro t lo lt; exact hc t lo (by omega))
    have b := peak_step J (A+n) i hi
    have c := hc (A+n) (by omega) (by omega)
    rw [←Nat.add_assoc]
    omega

theorem stock_growth (J A n Q i : Nat) (hi : i ≤ J+1) (hc : cap J A n Q) :
    stock J (A+n) i ≤ stock J A i + i*Q := by
  induction i with
  | zero => simp [stock]
  | succ i ih =>
    have a := ih (by omega)
    have b := peak_bound J A n Q (i+1) hi hc
    rw [stock,stock,Nat.succ_mul]
    omega

theorem strip_growth (J A n Q : Nat) (hc : cap J A n Q) :
    F J (A+n) ≤ F J A + (J+1)*Q :=
  stock_growth _ _ _ _ _ (by omega) hc

theorem propagate (J i t : Nat) (hi : i ≤ J) (act : 0 < h t J) :
    ∃ s, t ≤ s ∧ s ≤ t+i ∧ 0 < h s (J-i) := by
  induction i with
  | zero => exact ⟨t,by omega,by omega,act⟩
  | succ i ih =>
    obtain ⟨s,lo,up,pos⟩ := ih (by omega)
    by_cases b : 0 < h s (J-(i+1))
    · exact ⟨s,lo,by omega,b⟩
    · refine ⟨s+1,by omega,by omega,?_⟩
      change 0 < absDiff (h s (J-(i+1))) (h s (J-(i+1)+1))
      rw [show J-(i+1)+1=J-i by omega]
      unfold absDiff
      omega

theorem clean_reaches (J A n i : Nat) (hi : i ≤ J+1) (hc : cap J A n 0)
    (s : Nat) (lo : A ≤ s) (lt : s < A+n) :
    peak J (A+n) i ≤ peak J (s+1) i ∧ peak J (s+1) i ≤ peak J s i ∧
      peak J s i ≤ peak J A i := by
  have a := peak_bound J A (s-A) 0 i hi (by intro t u v; exact hc t u (by omega))
  have b := peak_step J s i hi
  have c := hc s lo lt
  have d := peak_bound J (s+1) (A+n-(s+1)) 0 i hi
    (by intro t u v; exact hc t (by omega) (by omega))
  rw [show A+(s-A)=s by omega] at a
  rw [show s+1+(A+n-(s+1))=A+n by omega] at d
  omega


theorem activation_clean (J A n i : Nat) (hi : i ≤ J+1) (hc : cap J A n 0)
    (act : ∃ t, A ≤ t ∧ t+J < A+n ∧ 0 < h t J)
    (same : stock J A i ≤ stock J (A+n) i) :
    peak J A i = 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have prev := stock_growth J A n 0 i (by omega) hc
    have last := peak_bound J A n 0 (i+1) hi hc
    rw [stock,stock] at same
    have z := ih (by omega) (by omega)
    apply Classical.byContradiction
    intro bad
    obtain ⟨t,lo,lt,act⟩ := act
    obtain ⟨s,low,up,pos⟩ := propagate J i t (by omega) act
    have a := clean_reaches J A n i (by omega) hc s (by omega) (by omega)
    have b := clean_reaches J A n (i+1) hi hc s (by omega) (by omega)
    have live : 0 < load J s (i+1) := by
      simp only [peak] at b last bad same
      omega
    have adj : load J s i = 0 := by
      cases i with
      | zero =>
        have h₀ := hc s (by omega) (by omega)
        simpa [load] using Nat.eq_zero_of_le_zero h₀
      | succ i => simp only [peak] at a z; omega
    have drop := (cell_step J s i (by omega)).2 live adj pos
    simp only [peak] at b last same bad
    omega

theorem drive (J A n Q : Nat) (hc : cap J A n Q)
    (act : ∃ t, A ≤ t ∧ t+J < A+n ∧ 0 < h t J)
    (bad : 0 < peak J A (J+1)) :
    F J (A+n) + 1 ≤ F J A + (J+1)*Q := by
  by_cases clean : Q=0
  · subst Q
    have lt : F J (A+n) < F J A := by
      apply Classical.byContradiction
      intro ge
      have z := activation_clean J A n (J+1) (by omega) hc act (Nat.le_of_not_gt ge)
      omega
    omega
  · have a := stock_growth J A n Q J (by omega) hc
    have b := peak_bound J A n Q (J+1) (by omega) hc
    unfold F
    rw [stock,stock,Nat.succ_mul]
    omega

theorem root_le (J A : Nat) : rootExcess A ≤ peak J A (J+1) := by
  rw [peak,load,ite_eq_right (by omega)]
  omega

theorem drive_nonunit (J A n Q : Nat) (hc : cap J A n Q)
    (act : ∃ t, A ≤ t ∧ t+J < A+n ∧ 0 < h t J)
    (nonunit : d nthPrime (A+1) 0 ≠ 1) :
    F J (A+n) + 1 ≤ F J A + (J+1)*Q := by
  have h := fullRoot_eq_two_mul_rootExcess_add_one A
  have a := root_le J A
  exact drive J A n Q hc act (by omega)

end Conjecture.StripPotential
