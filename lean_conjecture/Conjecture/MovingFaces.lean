import Conjecture.ShiftMaskSum
import Conjecture.ShiftMaskBudget

namespace Conjecture.MovingFaces
open ShiftMaskMass ShiftMaskSum ShiftMaskBudget LucasWindow

theorem counts (m t k : Nat) (h : t<2^m) :
    coeff m t k = (layer m t k, prior m t k) := by
  induction m generalizing t k with
  | zero =>
    have : t=0 := by simpa using h
    subst t
    cases k <;> simp [coeff,prior,layer,slice,ones,total,term,hits,binomial]
  | succ m ih =>
    have b : t/2 < 2^m := by rw [Nat.pow_succ] at h; omega
    generalize ht : t/2 = x at *
    rcases show t=2*x ∨ t=2*x+1 by omega with rfl|rfl
    · rw [coeff,ht,ih x k b,ih x (k-1) b,even_layer,even_prior]
      by_cases e : k=0 <;> simp [e,show 2*x%2=0 by omega]
    · rw [coeff,ht,ih x k b,ih x (k-1) b,odd_layer,odd_prior,even_layer]
      by_cases e : k=0 <;> simp [e,show (2*x+1)%2=1 by omega]

private theorem zero_mass (m r : Nat) : mass (value []) m r = 0 := by
  have eq (j : Nat) : d (value []) r j = 0 := by
    induction r generalizing j with
    | zero => rfl
    | succ r ih => simp [d,ih,absDiff]
  simp only [mass,eq,Nat.zero_mod]
  generalize 2^m=n
  induction n <;> simp_all [total]

theorem all_masks (m k : Nat) (xs : List Atom)
    (fit : ∀ y ∈ xs, y.2 < 2^m) :
    slice m k (mass (value xs) m) ≤ xs.length * (2^m * 6^k) := by
  induction xs with
  | nil =>
    simp only [List.length_nil,Nat.zero_mul,slice,zero_mass,ite_self]
    generalize 2^m=n
    induction n <;> simp_all [total]
  | cons x xs ih =>
    obtain ⟨a,t⟩ := x
    have ht : t < 2^m := fit (a,t) (by simp)
    specialize ih (fun y hy => fit y (by simp [hy]))
    have c := coeff_bound m t k
    rw [counts m t k ht] at c
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.le_trans (list_step m k a t xs ht) (Nat.add_le_add c ih)


private theorem mask_only (a u f : Nat → Nat) (w n r j : Nat)
    (per : ∀ i, u (i+2^w)%2 = u i%2)
    (expand : ∀ i, i<n → a i%2=(u i + f i)%2)
    (inside : j+r < n) (cut : 2^w ≤ r) : d a r j%2 = d f r j%2 := by
  have same (q i : Nat) (hi : i+q<n) :
      d a q i % 2 = (d u q i + d f q i) % 2 := by
    induction q generalizing i with
    | zero => exact expand i hi
    | succ q ih =>
      have e := ih i (by omega)
      have b := ih (i+1) (by omega)
      simp only [d,absDiff]
      omega
  have stop (q i : Nat) (hq : 2^w ≤ q) : d u q i % 2 = 0 := by
    induction hq generalizing i with
    | refl =>
      have e := frobenius_jump u w 0 i
      rw [Nat.zero_add,d,d,per] at e
      omega
    | step _ ih =>
      rw [d,absDiff_bit,ih,ih]
  have e := stop r j cut
  rw [same r j inside]
  omega

-- Arbitrary start restrictions, even for a prefix shorter than the enclosing cube.
theorem subsample (m k w n : Nat) (a u : Nat → Nat) (xs : List Atom)
    (per : ∀ i, u (i+2^w)%2 = u i%2)
    (expand : ∀ i, i<n → a i%2=(u i + value xs i)%2)
    (take : Nat → Nat → Nat)
    (valid : ∀ r i, take r i ≠ 0 →
      2^w ≤ r ∧ i+r < n ∧ take r i ≤ d a r i % 2) :
    slice m k (fun r => total (take r) (2^m)) ≤ slice m k (mass (value xs) m) := by
  have single (r : Nat) : total (take r) (2^m) ≤ mass (value xs) m r := by
    unfold mass
    generalize 2^m=B
    induction B with
    | zero => exact Nat.le_refl _
    | succ i ih =>
      rw [total,total]
      apply Nat.add_le_add ih
      by_cases h : take r i = 0
      · omega
      obtain ⟨c,b,t⟩ := valid r i h
      rwa [← mask_only a u (value xs) w n r i per expand b c]
  generalize eg : (fun r => total (take r) (2^m)) = g
  have cmp (r : Nat) : g r ≤ mass (value xs) m r := by rw [← eg]; exact single r
  unfold slice
  generalize 2^m=B
  induction B with
  | zero => exact Nat.le_refl _
  | succ r ih =>
    rw [total,total]
    apply Nat.add_le_add ih
    split
    · exact cmp r
    exact Nat.le_refl _

theorem restricted (m k w n : Nat) (a u : Nat → Nat) (xs : List Atom)
    (fit : ∀ y ∈ xs, y.2 < 2^m)
    (per : ∀ i, u (i+2^w)%2 = u i%2)
    (expand : ∀ i, i<n → a i%2=(u i + value xs i)%2)
    (take : Nat → Nat → Nat)
    (valid : ∀ r i, take r i ≠ 0 →
      2^w ≤ r ∧ i+r < n ∧ take r i ≤ d a r i % 2) :
    slice m k (fun r => total (take r) (2^m)) ≤ xs.length * (2^m*6^k) := by
  exact Nat.le_trans (subsample m k w n a u xs per expand take valid) (all_masks m k xs fit)

end Conjecture.MovingFaces
