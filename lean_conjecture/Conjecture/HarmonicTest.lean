import Conjecture.MeshContent

namespace Conjecture.HarmonicTest
open RootLyapunov GreedyFootprint RecordLoss MeshContent

/-- The unmarked part of a single height class, with integer weights. -/
private theorem fiber (w : Nat → Nat) (S A d : Nat) (pos : 0 < d)
    (wt : ∀ t, t ≤ S → (S+1-t) * w t ≤ A)
    (span : ∀ t b, t ≤ b → b ≤ S → 0 < w t → 0 < w b →
      d * (b+1-t) ≤ 3 * (S+1-b)) :
    sumRange w 0 (S+1) ≤ 3*A/d := by
  have cut (n : Nat) (h : n ≤ S+1) : sumRange w 0 n ≤ 3*A/d := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ b ih =>
      rw [sumRange, Nat.zero_add]
      by_cases z : w b = 0
      · rw [z,Nat.add_zero]
        exact ih (by omega)
      obtain ⟨t,hot,first⟩ := least_nat_witness (P := fun i => 0 < w i) ⟨b, by omega⟩
      have ord := first b (by omega)
      have diam := span t b ord (by omega) hot (by omega)
      have cost (k : Nat) (le : k ≤ b+1) :
          (S+1-b) * sumRange w 0 k ≤ (k-t) * A := by
        induction k with
        | zero => simp [sumRange]
        | succ k prev =>
          rw [sumRange, Nat.zero_add, Nat.mul_add]
          by_cases before : k < t
          · have h0 : w k = 0 := Nat.eq_zero_of_not_pos fun a => Nat.not_le_of_gt before (first _ a)
            simp only [h0, Nat.mul_zero, Nat.add_zero]
            exact Nat.le_trans (prev (by omega)) (Nat.mul_le_mul_right _ (by omega))
          rw [show k+1-t=k-t+1 by omega,Nat.succ_mul]
          exact Nat.add_le_add (prev (by omega))
            (Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) (wt k (by omega)))
      have c := cost (b+1) (by omega)
      rw [sumRange,Nat.zero_add] at c
      apply (Nat.le_div_iff_mul_le pos).mpr
      apply Nat.le_of_mul_le_mul_left _ (show 0 < S+1-b by omega)
      rw [← Nat.mul_assoc]
      apply Nat.le_trans (Nat.mul_le_mul_right d c)
      rw [Nat.mul_comm _ d, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm _ 3]
      exact Nat.mul_le_mul_right _ diam
  exact cut _ (Nat.le_refl _)

private theorem split_bound (w h : Nat → Nat) (S A H : Nat)
    (wt : ∀ t, t ≤ S → (S+1-t) * w t ≤ A)
    (range : ∀ t, t ≤ S → 0 < w t → 2 ≤ h t ∧ h t ≤ H)
    (span : ∀ t b, t ≤ b → b ≤ S → 0 < w t → 0 < w b → h t = h b →
      (2*h t-3) * (b+1-t) ≤ 3 * (S+1-b)) :
    sumRange w 0 (S+1) ≤ sumRange (fun p => (3*A)/(2*p-3)) 2 (H-1) := by
  let g := fun p t => if h t=p then w t else 0
  have step (p : Nat) (ge : 2 ≤ p) : sumRange (g p) 0 (S+1) ≤ 3*A/(2*p-3) := by
    apply fiber _ _ _ _ (by omega)
    · intro t le
      unfold g
      split
      · exact wt _ le
      simp
    intro t b l u a c
    unfold g at a c
    split at a <;> split at c
    · have := span t b l u a c (by omega)
      rwa [show h t=p by omega] at this
    all_goals omega
  have aux (n : Nat) :
      sumRange (fun t => if h t < 2+n then w t else 0) 0 (S+1) ≤
        sumRange (fun p => 3*A/(2*p-3)) 2 n := by
    induction n with
    | zero =>
      have e (m : Nat) (l : m ≤ S+1) :
          sumRange (fun t => if h t < 2+0 then w t else 0) 0 m = 0 := by
        induction m with
        | zero => rfl
        | succ m prev =>
          rw [sumRange,Nat.zero_add,prev (by omega)]
          have := range m (by omega)
          split <;> omega
      exact Nat.le_of_eq (e _ (by omega))
    | succ n prev =>
      have eq (t : Nat) : (if h t < 2+(n+1) then w t else 0) =
          (if h t < 2+n then w t else 0) + g (2+n) t := by
        unfold g
        split <;> split <;> split <;> omega
      simp only [eq,sumRange_add,sumRange]
      rw [sumRange] at prev
      have := step (2+n) (by omega)
      rw [sumRange] at this
      omega
  apply Nat.le_trans _ (aux (H-1))
  apply sumRange_mono
  intro t lt
  rw [Nat.zero_add]
  have := range t (by omega)
  split <;> omega

/-- In the first r positions of row t there is a k-site interval whose
tip attains its common divisor q along a path of unchanged height. -/
def Mark (a : Nat → Nat) (t r : Nat) : Prop :=
  ∃ i l q, i+l < r ∧ 3 ≤ q ∧ 3*r ≤ q*(l+1) ∧
    d (d a t) l i = q ∧ d a t (leaf (d a t) l i) = q ∧
    ∀ j, i ≤ j → j ≤ i+l → q ∣ d a t j

private theorem ordered (a : Nat → Nat) {t b S : Nat} (tb : t ≤ b) (bs : b ≤ S) :
    pathColumn a S b ≤ pathColumn a S t ∧ value a S b ≤ value a S t := by
  have bound := leaf_bounds (d a t) (b-t) (pathColumn a S b)
  rw [← path_restart a S t b tb bs, ← d_restart, show t+(b-t)=b by omega] at bound
  exact ⟨bound.1,bound.2.2⟩

private theorem shared (a : Nat → Nat)
    (par : ∀ t i, d a t i % 2 = if i=0 then 1 else 0)
    {t b S : Nat} (tb : t ≤ b) (bs : b ≤ S)
    (eq : value a S t / 2 = value a S b / 2) : value a S t = value a S b := by
  obtain ⟨col,ord⟩ := ordered a tb bs
  have x : value a S t % 2 = if pathColumn a S t = 0 then 1 else 0 := par _ _
  have y : value a S b % 2 = if pathColumn a S b = 0 then 1 else 0 := par _ _
  split at x <;> split at y <;> omega

private theorem mark_of_equal (a : Nat → Nat) {t b S : Nat}
    (tb : t ≤ b) (bs : b ≤ S)
    (hot : 3 ≤ value a S t) (eq : value a S t = value a S b)
    (wide : 3*(S+1-t) ≤ value a S t * (b+1-t)) : Mark a t (S+1-t) := by
  let j := pathColumn a S b
  have fit : j ≤ S-b := pathColumn_fit _ _ _
  have tip : d (d a t) (b-t) j = value a S t := by
    rw [← d_restart,show t+(b-t)=b by omega]
    exact eq.symm
  have raw : d a t (leaf (d a t) (b-t) j) = value a S t := by
    unfold j
    rw [← path_restart a S t b tb bs]; rfl
  have base := lossless_divides (d a t) (b-t) j (raw.trans tip.symm)
  rw [tip] at base
  exact ⟨j,b-t,_,by omega,hot,by rwa [show b-t+1=b+1-t by omega],tip,raw,base⟩

/-- Harmonic weight of all negative tests at a failed prime tip. The
upper limit uses only the gap actually selected by this path. -/
theorem prime_lag (S A : Nat) (w : Nat → Nat)
    (hot : d nthPrime (S+1) 0 ≠ 1)
    (wt : ∀ t, t ≤ S → (S+1-t) * w t ≤ A)
    (miss : ∀ t, t ≤ S → 0 < w t → ¬ Mark (d nthPrime 1) t (S+1-t)) :
    sumRange w 0 (S+1) ≤ sumRange (fun p => (3*A)/(2*p-3)) 2
        (value (d nthPrime 1) S 0 / 2 - 1) := by
  let a := d nthPrime 1
  have par (t i : Nat) : d a t i % 2 = if i=0 then 1 else 0 := by
    unfold a
    rw [← d_restart,Nat.add_comm 1]
    cases i with
    | zero => exact prime_left_odd (by omega)
    | succ i => rw [prime_tail_half]; simp
  have top : 3 ≤ value a S S := by
    unfold value a
    rw [show pathColumn (d nthPrime 1) S S = 0 by have := pathColumn_fit (d nthPrime 1) S S; omega,
      ← d_restart,Nat.add_comm 1]
    have := prime_left_odd (k := S+1) (by omega)
    omega
  have high (t : Nat) (le : t ≤ S) (pos : 0 < w t) : 4 ≤ value a S t := by
    have lo := (ordered a le (Nat.le_refl S)).2
    by_cases h : value a S t = 3
    · exact False.elim (miss t le pos
        (mark_of_equal a le (Nat.le_refl S) (by omega) (by omega) (by rw [h]; exact Nat.le_refl _)))
    omega
  apply split_bound w (fun t => value a S t / 2) _ _ _ wt
  · intro t le p
    have := high t le p
    have := (ordered a (Nat.zero_le t) le).2
    change 2 ≤ value a S t / 2 ∧ value a S t / 2 ≤ value a S 0 / 2
    omega
  intro t b tb bs p _ eq
  have v := high t (by omega) p
  have sm : value a S t * (b+1-t) < 3*(S+1-t) := by
    apply Nat.lt_of_not_ge
    exact fun h => miss t (by omega) p
      (mark_of_equal a tb bs (by omega) (shared a par tb bs eq) h)
  rw [Nat.sub_mul]
  have := Nat.mul_le_mul_right (b+1-t) (show 2*(value a S t / 2) ≤ value a S t by omega)
  omega

end Conjecture.HarmonicTest
