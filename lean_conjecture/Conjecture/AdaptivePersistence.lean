import Conjecture.MeshContent
import Conjecture.PaletteProjection

namespace Conjecture.Persistence

open RootLyapunov RecordLoss GreedyFootprint

private theorem swaps (f : Nat → Nat → Nat) (i n j m : Nat) :
    sumRange (fun x => sumRange (f x) j m) i n =
      sumRange (fun y => sumRange (fun x => f x y) i n) j m := by
  induction m with
  | zero =>
    simp only [sumRange]
    induction n with
    | zero => rfl
    | succ n ih => simp only [sumRange, ih, Nat.add_zero]
  | succ m ih =>
    simp only [sumRange, sumRange_add, ih]

private theorem inside (f : Nat → Nat) (i n x : Nat) (l : i ≤ x) (r : x < i+n) :
    f x ≤ sumRange f i n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumRange]
    by_cases h : x=i+n
    · subst x; omega
    · have := ih (by omega); omega

private theorem narrow (f : Nat → Nat) (i n c : Nat)
    (unit : ∀ x, i ≤ x → x < i+n → f x ≤ 1)
    (span : ∀ x y, i ≤ x → x ≤ y → y < i+n → 0 < f x → 0 < f y → y < x+c) :
    sumRange f i n ≤ c := by
  by_cases e : ∃ x, i ≤ x ∧ x < i+n ∧ 0 < f x
  · obtain ⟨x,⟨xl,xr,pos⟩,first⟩ := least_nat_witness e
    have aux (m : Nat) (hm : m ≤ n) :
        sumRange f i m ≤ min c (i+m-x) := by
      induction m with
      | zero => simp [sumRange]
      | succ m ih =>
        rw [sumRange]
        have old := ih (by omega)
        by_cases z : f (i+m) = 0
        · omega
        have a := first (i+m) ⟨by omega,by omega,by omega⟩
        have b := span x (i+m) xl a (by omega) pos (by omega)
        have d := unit (i+m) (by omega) (by omega)
        omega
    have := aux n (by omega)
    omega
  · have aux (m : Nat) (hm : m ≤ n) : sumRange f i m = 0 := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [sumRange, ih (by omega)]
        have h : ¬ 0 < f (i+m) := fun p => e ⟨_,by omega,by omega,p⟩
        omega
    rw [aux n (by omega)]; omega

/-- Charge a collection of sites to witnesses. Each witness pays only
for the diameter of the sites it can serve, measured in lattice points. -/
theorem cover (i n j m : Nat) (fee w : Nat → Nat) (rel : Nat → Nat → Prop)
    (unit : ∀ x, i ≤ x → x < i+n → w x ≤ 1)
    (hits : ∀ x, i ≤ x → x < i+n → 0 < w x → ∃ y, j ≤ y ∧ y < j+m ∧ rel x y)
    (span : ∀ y, j ≤ y → y < j+m → ∀ x z, i ≤ x → x ≤ z → z < i+n →
      0 < w x → 0 < w z → rel x y → rel z y → z < x + fee y) :
    sumRange w i n ≤ sumRange fee j m := by
  classical
  let f := fun x y => if rel x y then w x else 0
  have a : sumRange w i n ≤ sumRange (fun x => sumRange (f x) j m) i n := by
    apply sumRange_mono
    intro k hk
    by_cases pos : 0 < w (i+k)
    · obtain ⟨y,l,r,h⟩ := hits (i+k) (by omega) (by omega) pos
      have h' := inside (f (i+k)) j m y l r
      simpa only [f, ite_eq_left h] using h'
    · omega
  rw [swaps] at a
  apply Nat.le_trans a
  apply sumRange_mono
  intro k hk
  apply narrow
  · intro x l r
    have := unit x l r
    unfold f; split <;> omega
  · intro x z l h r p q
    by_cases u : rel x (j+k)
    · by_cases v : rel z (j+k)
      · simp only [f, ite_eq_left u, ite_eq_left v] at p q
        exact span (j+k) (by omega) (by omega) x z l h r p q u v
      · simp [f,v] at q
    · simp [f,u] at p

/-- A nonincreasing integer trace pays L(q) exceptional starts at
level q. We charge even an unfinished last plateau at the boundary. -/
theorem adaptive (V L w : Nat → Nat) (D lo H : Nat)
    (mono : ∀ r t, r ≤ t → t < D → V t ≤ V r)
    (range : ∀ r, r < D → 0 < w r → lo ≤ V r ∧ V r ≤ H)
    (unit : ∀ r, r < D → w r ≤ 1)
    (miss : ∀ r, r < D → 0 < w r → r+L (V r) < D → V (r+L (V r)) < V r) :
    sumRange w 0 D ≤ sumRange L lo (H+1-lo) := by
  apply cover 0 D lo (H+1-lo) L w (fun r q => V r = q)
  · intro x _ h; exact unit x (by omega)
  · intro x _ h p
    have b := range x (by omega) p
    exact ⟨V x,b.1,by omega,rfl⟩
  · intro q _ _ x z _ le fit px _ ex ez
    apply Nat.lt_of_not_ge
    intro bad
    have hi : x+L (V x) ≤ z := by rw [ex]; omega
    have a := mono _ z hi (by omega)
    have b := miss x (by omega) px (by omega)
    omega

/-- Exact survival in a cone of length k+1, including a nonzero tip
when q is positive. -/
def Survives (a : Nat → Nat) (r i k q : Nat) : Prop :=
  d a (r+k) i = q ∧ ∀ j, i ≤ j → j ≤ i+k → d a r j = 0 ∨ d a r j = q

/-- Maxima along an entire prefix or a translated triangle. The cap
and attaining site characterize the maximum without choosing a tie rule. -/
def Maxima (a M : Nat → Nat) (i N : Nat) : Prop :=
  ∀ r, r ≤ N → (∀ j, i ≤ j → j+r ≤ i+N → d a r j ≤ M r) ∧
    ∃ j, i ≤ j ∧ j+r ≤ i+N ∧ d a r j = M r

theorem maximum_budget (a M L w : Nat → Nat) (i N D lo H : Nat)
    (maxima : Maxima a M i N) (fit : D ≤ N+1)
    (range : ∀ r, r < D → 0 < w r → lo ≤ M r ∧ M r ≤ H)
    (unit : ∀ r, r < D → w r ≤ 1)
    (miss : ∀ r, r < D → 0 < w r → ∀ j, i ≤ j → j+r+L (M r) ≤ i+N →
      ¬ Survives a r j (L (M r)) (M r)) :
    sumRange w 0 D ≤ sumRange L lo (H+1-lo) := by
  have mono (r t : Nat) (le : r ≤ t) (ht : t < D) : M t ≤ M r := by
    obtain ⟨j,l,u,e⟩ := (maxima t (by omega)).2
    have c := cone_cap (d a r) (t-r) j (M r)
      (fun x xl xu => (maxima r (by omega)).1 x (by omega) (by omega))
    rw [← d_restart, show r+(t-r)=t by omega, e] at c
    exact c
  apply adaptive M L w D lo H mono range unit
  intro r hr p ht
  have b := mono r _ (by omega : r ≤ r+L (M r)) ht
  apply Nat.lt_of_le_of_ne b
  intro e
  obtain ⟨j,l,u,q⟩ := (maxima (r+L (M r)) (by omega)).2
  refine miss r hr p j l (by omega) ⟨q.trans e,?_⟩
  exact extremal_seeds (d a r) (L (M r)) j (M r)
    (fun x xl xu => (maxima r (by omega)).1 x (by omega) (by omega))
    (by rw [← d_restart, q, e])

/-- Along the chosen path, the corresponding conclusion is divisibility.
If the base is below twice the path height, survival follows. -/
def PathBlock (a : Nat → Nat) (s r k q : Nat) : Prop :=
  let j := pathColumn a s (r+k)
  d a (r+k) j = q ∧ (∀ x, j ≤ x → x ≤ j+k → q ∣ d a r x) ∧
    (Survives a r j k q ∨ ∃ x, j ≤ x ∧ x ≤ j+k ∧ 2*q ≤ d a r x)

theorem path_budget (a L w : Nat → Nat) (s D lo H : Nat) (fit : D ≤ s+1)
    (range : ∀ r, r < D → 0 < w r →
      lo ≤ MeshContent.value a s r ∧ MeshContent.value a s r ≤ H)
    (unit : ∀ r, r < D → w r ≤ 1)
    (miss : ∀ r, r < D → 0 < w r →
      ¬ PathBlock a s r (L (MeshContent.value a s r)) (MeshContent.value a s r)) :
    sumRange w 0 D ≤ sumRange L lo (H+1-lo) := by
  let V := MeshContent.value a s
  have mono (r t : Nat) (le : r ≤ t) (ht : t < D) : V t ≤ V r := by
    have z := (leaf_bounds (d a r) (t-r) (pathColumn a s t)).2.2
    rw [← d_restart, show r+(t-r)=t by omega, ← path_restart a s r t le (by omega)] at z
    exact z
  apply adaptive V L w D lo H mono range unit
  intro r hr p ht
  have b := mono r _ (by omega : r ≤ r+L (V r)) ht
  apply Nat.lt_of_le_of_ne b
  intro e
  let k := L (V r)
  let j := pathColumn a s (r+k)
  have eq : d a (r+k) j = V r := e
  have restart : pathColumn a s r = leaf (d a r) k j := by
    have h := path_restart a s r (r+k) (by omega) (by unfold k; omega)
    rw [show r+k-r=k by omega] at h
    exact h
  have f : d a r (leaf (d a r) k j) = d (d a r) k j := by
    rw [← restart, ← d_restart, eq]
    rfl
  have div := lossless_divides (d a r) k j f
  rw [← d_restart,eq] at div
  apply miss r hr p
  refine ⟨eq,div,?_⟩
  by_cases big : ∃ x, j ≤ x ∧ x ≤ j+k ∧ 2*V r ≤ d a r x
  · exact .inr big
  left
  refine ⟨eq,?_⟩
  intro x xl xu
  obtain ⟨m,hm⟩ := div x xl xu
  have lt : d a r x < 2*V r := Nat.lt_of_not_ge (fun h => big ⟨x,xl,xu,h⟩)
  match m with
  | 0 => left; simpa using hm
  | 1 => right; simpa using hm
  | m+2 =>
    have g := Nat.mul_le_mul_left (V r) (by omega : 2 ≤ m+2)
    rw [Nat.mul_comm _ 2] at g
    omega

end Conjecture.Persistence
