import Conjecture.ColorGraft

namespace Conjecture.ResidueGraft

open Admissibility Obstruction ColorGraft

/-- Count the selected integers in the half-open interval (start,start+length]. -/
noncomputable def windowCount (P : Nat → Prop) (start length : Nat) : Nat := by
  classical
  exact ((List.range length).filter (fun j => decide (P (start+1+j)))).length

/-- Enumerate all survivors above the cutoff, transferring cumulative quotas to
term bounds and moving-window quotas to physical gaps at those terms. -/
theorem select_from_windows (P : Nat → Prop) (B : Nat) (U G : Nat → Nat)
    (totals : ∀ n, n+1 ≤ windowCount P B (U n))
    (holes : ∀ x, B≤x → 1 ≤ windowCount P x (G x)) :
    ∃ t : Nat → Nat, B<t 0 ∧ (∀ i, t i<t (i+1)) ∧ (∀ i, P (t i)) ∧
      (∀ i, t i≤B+U i ∧ t (i+1)-t i≤G (t i)) ∧
      ∀ x, B<x → P x → ∃ i, t i=x := by
  classical
  have step (b l : Nat) : windowCount P b (l+1) =
      windowCount P b l + (if P (b+l+1) then 1 else 0) := by
    by_cases h : P (b+l+1) <;>
      simp [windowCount,List.range_succ,List.filter_append,show b+1+l=b+l+1 by omega,h]
  have mono (b : Nat) {u v : Nat} (h : u≤v) : windowCount P b u ≤ windowCount P b v := by
    induction v with
    | zero => rw [show u=0 by omega]; exact Nat.le_refl _
    | succ v ih =>
      rcases Nat.lt_or_eq_of_le h with lt|rfl
      · exact Nat.le_trans (ih (by omega)) (by rw [step]; omega)
      · exact Nat.le_refl _
  have add (b u v : Nat) : windowCount P b (u+v) =
      windowCount P b u + windowCount P (b+u) v := by
    induction v with
    | zero => rfl
    | succ v ih =>
      rw [show u+(v+1)=(u+v)+1 by omega,step,ih,step,
        show b+(u+v)+1=b+u+v+1 by omega, Nat.add_assoc]
  let s (i : Nat) := Classical.choose (least_nat_witness (P := fun l => i+1≤windowCount P B l)
    ⟨U i,totals i⟩)
  have spec (i : Nat) : i+1≤windowCount P B (s i) ∧
      ∀ l, i+1≤windowCount P B l → s i≤l :=
    Classical.choose_spec (least_nat_witness (P := fun l => i+1≤windowCount P B l) ⟨U i,totals i⟩)
  have rank (i : Nat) : 0<s i ∧ windowCount P B (s i)=i+1 ∧ P (B+s i) := by
    have lo := (spec i).1
    cases he : s i with
    | zero => rw [he] at lo; change i+1 ≤ 0 at lo; omega
    | succ l =>
      have prev : windowCount P B l ≤ i := by
        apply Nat.le_of_not_gt
        intro h
        have := (spec i).2 l h; omega
      rw [he,step] at lo
      by_cases hit : P (B+l+1)
      · rw [ite_eq_left hit] at lo
        exact ⟨by omega,by rw [step,ite_eq_left hit]; omega, by simpa [Nat.add_assoc] using hit⟩
      · rw [ite_eq_right hit] at lo; omega
  let t (i : Nat) := B+s i
  refine ⟨t,by have := (rank 0).1; dsimp [t]; omega,?_,fun i => (rank i).2.2,?_,?_⟩
  · intro i
    have lt : s i < s (i+1) := by
      apply Nat.lt_of_not_ge
      intro hn
      have h := mono B hn
      rw [(rank _).2.1,(rank _).2.1] at h
      omega
    dsimp [t]; omega
  · intro i
    have first := (spec i).2 _ (totals i)
    have extra := holes (t i) (by dsimp [t]; omega)
    have reach : i+1+1 ≤ windowCount P B (s i + G (t i)) := by
      rw [add,(rank i).2.1]; change 1 ≤ windowCount P (B+s i) (G (t i)) at extra; omega
    have next := (spec (i+1)).2 _ reach
    change B+s i≤B+U i ∧ B+s (i+1)-(B+s i)≤G (t i)
    omega
  · intro x above keep
    let l := x-B-1
    have endpoint : B+l+1=x := by dsimp [l]; omega
    let j := windowCount P B l
    have hit : windowCount P B (l+1)=j+1 := by rw [step,endpoint,ite_eq_left keep]
    have bound := (spec j).2 (l+1) (Nat.le_of_eq hit.symm)
    have exactIndex : s j=l+1 := by
      apply Classical.byContradiction
      intro hn
      have h := mono B (show s j≤l by omega)
      rw [(rank j).2.1] at h
      change j+1≤j at h; omega
    exact ⟨j,by dsimp [t]; rw [exactIndex]; omega⟩

/-- Each prime has its own omitted residue. -/
def Avoids (r : Nat → Nat) (x : Nat) : Prop := ∀ q, IsPrime q → x%q ≠ r q

/-- An arbitrary system of omitted residues compatible with the failed prefix
produces a countermodel as soon as its cumulative and local quotas hold. -/
theorem graft_from_residue_windows (m B : Nat) (hm : 2≤m) (r U G : Nat → Nat)
    (valid : ∀ q, IsPrime q → r q < q)
    (pre : ∀ i, i≤m+1 → Avoids r (graftPrefix m i))
    (cutoff : graftPrefix m (m+1) ≤ B)
    (totals : ∀ n, n+1 ≤ windowCount (Avoids r) B (U n))
    (holes : ∀ x, B≤x → 1 ≤ windowCount (Avoids r) x (G x)) :
    ∃ a : Nat → Nat, a 0=2 ∧ a 1=3 ∧ (∀ n, a n<a (n+1)) ∧
      AdmissibleTail (fun i => a (i+1)) ∧
      (∀ k, 1≤k → k≤m+1 → d a k 0=1) ∧ d a (m+2) 0=2*m+3 ∧
      (∀ i, a (m+3+i)≤B+U i ∧ a (m+3+i+1)-a (m+3+i)≤G (a (m+3+i))) := by
  obtain ⟨t, start, inc, sat, bounds, _⟩ := select_from_windows (Avoids r) B U G totals holes
  obtain ⟨a, h0, h1, mono, tailOK, safe, fail, after⟩ :=
    splice_failed_prefix m hm (Avoids r) pre t (Nat.lt_of_le_of_lt cutoff start) inc sat
  refine ⟨a,h0,h1,mono,fun q hq => ⟨r q,valid q hq,fun i => tailOK i q hq⟩,safe,fail,?_⟩
  intro i
  rw [after i,show m+3+i+1 = m+3+(i+1) by omega,after (i+1)]
  exact bounds i

end Conjecture.ResidueGraft
