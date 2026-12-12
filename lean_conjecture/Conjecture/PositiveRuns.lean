import Conjecture.MeshContent

namespace Conjecture.PositiveRuns

open RootLyapunov GreedyFootprint

/-- Control required only at the initial cut. Width is measured in steps. -/
def Initial (a : Nat → Nat) (S A B : Nat) : Prop :=
  ∀ i n q, i+n+A ≤ S → 2 ≤ q →
    (∀ j, i ≤ j → j ≤ i+n → q ∣ d a A j) →
    (∃ j, i ≤ j ∧ j ≤ i+n ∧ d a A j ≠ 0) → n ≤ B

/-- A positive run only counts when its values span at least two units. -/
def Runs (a : Nat → Nat) (S A : Nat) (P : Nat → Nat) : Prop :=
  ∀ r i n, A ≤ r → r+i+n ≤ S → (∀ j, i ≤ j → j ≤ i+n → 0 < d a r j) →
    (∃ j k, i ≤ j ∧ j ≤ i+n ∧ i ≤ k ∧ k ≤ i+n ∧ d a r j + 2 ≤ d a r k) →
    n ≤ P r

private theorem step {q x y : Nat} (h : q ∣ absDiff x y) : q ∣ x ↔ q ∣ y := by
  unfold absDiff at h
  rcases Nat.le_total x y with xy|yx
  · rw [Nat.sub_eq_zero_of_le xy,Nat.zero_add] at h
    exact ⟨fun hx => by simpa [Nat.sub_add_cancel xy] using Nat.dvd_add h hx,
      fun hy => (Nat.dvd_sub_iff_right xy (by assumption)).mp h⟩
  · rw [Nat.sub_eq_zero_of_le yx,Nat.add_zero] at h
    exact ⟨fun hx => (Nat.dvd_sub_iff_right yx (by assumption)).mp h,
      fun hy => by simpa [Nat.sub_add_cancel yx] using Nat.dvd_add h hy⟩

private theorem jump (a : Nat → Nat) (S A B t i : Nat)
    (initial : Initial a S A B) (fit : i+t ≤ S) (long : A+B < t)
    (big : 2 ≤ d a t i) :
    ∃ r k, A ≤ r ∧ r < t ∧ i ≤ k ∧ k ≤ i+(t-r) ∧ d a t i < d a r k ∧
      (∀ j, i ≤ j → j ≤ i+(t-r) → 0 < d a r j) ∧
      (∃ j, i ≤ j ∧ j ≤ i+(t-r) ∧ d a r j + 2 ≤ d a r k) := by
  let q := d a t i
  let good := fun r => ∀ j, i ≤ j → j ≤ i+(t-r) → q ∣ d a r j
  have top : good t := by
    intro j lo hi
    rw [show j=i by omega]
    exact Nat.dvd_refl _
  have low : ¬ good A := by
    intro ok
    obtain ⟨p,w,le⟩ := leaf_bounds (d a A) (t-A) i
    rw [← d_restart, show A+(t-A)=t by omega] at le
    have := initial i (t-A) q (by omega) big ok ⟨_,p,w,by omega⟩
    omega
  have ex : ∃ r, A ≤ r ∧ r < t ∧ ¬good r ∧ good (r+1) := by
    suffices ∀ m, A ≤ m → m ≤ t → good m →
        ∃ r, A ≤ r ∧ r < t ∧ ¬good r ∧ good (r+1) from this t (by omega) (by omega) top
    intro m
    induction m with
    | zero => intro am _ gm; rw [show A=0 by omega] at low; contradiction
    | succ m ih =>
      intro am mt gm
      by_cases eq : A=m+1
      · subst A; contradiction
      by_cases g : good m
      · exact ih (by omega) (by omega) g
      exact ⟨m,by omega,by omega,g,gm⟩
  obtain ⟨r,ar,rt,bad,next⟩ := ex
  have equiv : ∀ j, i ≤ j → j ≤ i+(t-r) → (q ∣ d a r i ↔ q ∣ d a r j) := by
    intro j
    induction j with
    | zero => intro h _; rw [show i=0 by omega]
    | succ j ih =>
      intro lo hi
      by_cases e : i=j+1
      · rw [e]
      exact (ih (by omega) (by omega)).trans (step (next j (by omega) (by omega)))
  have pos : ∀ j, i ≤ j → j ≤ i+(t-r) → 0 < d a r j := by
    intro j lo hi
    apply Nat.pos_of_ne_zero
    intro z
    have seed := (equiv j lo hi).mpr (by rw [z]; exact Nat.dvd_zero _)
    exact bad (fun k kl kh => (equiv k kl kh).mp seed)
  have m := leaf_bounds (d a (r+1)) (t-(r+1)) i
  rw [← d_restart,show r+1+(t-(r+1))=t by omega] at m
  let j := leaf (d a (r+1)) (t-(r+1)) i
  have jl : i ≤ j := m.1
  have ju : j+1 ≤ i+(t-r) := by unfold j; omega
  have dif : q ≤ absDiff (d a r j) (d a r (j+1)) := m.2.2
  have pl := pos j jl (by omega)
  have pr := pos (j+1) (by omega) ju
  unfold absDiff q at dif
  rcases Nat.le_total (d a r j) (d a r (j+1)) with a1|a2
  · exact ⟨r,j+1,ar,rt,by omega,ju,by omega,pos,j,jl,by omega,by omega⟩
  · exact ⟨r,j,ar,rt,jl,by omega,by omega,pos,j+1,by omega,ju,by omega⟩

private theorem sub_sum (f : Nat → Nat) (A n m : Nat) (nm : n ≤ m) :
    sumRange f A n ≤ sumRange f A m := by
  induction m with
  | zero => rw [show n=0 by omega]; exact Nat.le_refl _
  | succ m ih =>
    by_cases h : n=m+1
    · rw [h]; exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

/-- Backwards jumps visit distinct rows of strictly greater height.
L is arbitrary and makes the bound the sum of the largest few runs. -/
theorem excursion (a : Nat → Nat) (S A B H L : Nat) (P : Nat → Nat)
    (initial : Initial a S A B) (runs : Runs a S A P)
    (cap : ∀ i, A+i ≤ S → d a A i ≤ H)
    (t i : Nat) (atime : A ≤ t) (fit : i+t ≤ S) (big : 2 ≤ d a t i) :
    t-A ≤ B + (H-d a t i)*L + sumRange (fun r => P r-L) A (t-A) := by
  induction t using Nat.strongRecOn generalizing i with
  | ind t ih =>
    by_cases short : t ≤ A+B
    · omega
    obtain ⟨r,k,ar,rt,kl,kh,inc,pos,j,jl,jh,spread⟩ :=
      jump a S A B t i initial fit (by omega) big
    have pr := runs r i (t-r) ar (by omega) pos ⟨j,k,jl,jh,kl,kh,spread⟩
    have high : d a r k ≤ H := by
      have h := cone_cap (d a A) (r-A) k H (fun j _ hj => cap j (by omega))
      rw [← d_restart, show A+(r-A)=r by omega] at h
      exact h
    have prev := ih r rt k ar (by omega) (by omega)
    have sum := sub_sum (fun r => P r-L) A (r-A+1) (t-A) (by omega)
    rw [sumRange,show A+(r-A)=r by omega] at sum
    have step := Nat.mul_le_mul_right L (show H-d a r k+1 ≤ H-d a t i by omega)
    rw [Nat.succ_mul] at step
    omega

theorem binary_of_runs (a : Nat → Nat) (S A B H L : Nat) (P : Nat → Nat)
    (initial : Initial a S A B) (runs : Runs a S A P)
    (cap : ∀ i, A+i ≤ S → d a A i ≤ H)
    (cost : B + (H-2)*L + sumRange (fun r => P r-L) A (S-A) < S-A) :
    d a S 0 ≤ 1 := by
  apply Nat.le_of_not_gt
  intro h
  have := excursion a S A B H L P initial runs cap S 0 (by omega) (by omega) h
  have := Nat.mul_le_mul_right L (show H-d a S 0 ≤ H-2 by omega)
  omega

end Conjecture.PositiveRuns
