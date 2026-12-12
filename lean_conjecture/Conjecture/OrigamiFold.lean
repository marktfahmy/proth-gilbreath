import Conjecture.DeepBlockEntropy

namespace Conjecture.OrigamiFold

/-- Theorem O (Exact Origami Mirror-Symmetry Dichotomy): on any integer interval
`[a, b]` with `a + 2 ≤ b`, every iterated endpoint fold `endpointFold cs` is either
globally affine of slope `+1` or `-1` on `[a, b]`, or has an interior mirror pivot
`p ∈ (a, b)` where `endpointFold cs (p - k) = endpointFold cs (p + k)` for every
symmetric offset `k` staying inside `[a, b]`. -/
theorem endpointFold_affine_or_mirror (cs : List Nat) (a b : Nat) (hab : a + 2 ≤ b) :
    (∃ y, (∀ x, a ≤ x → x ≤ b → endpointFold cs x = y + (x - a)) ∨
          (∀ x, a ≤ x → x ≤ b → endpointFold cs x = y + (b - x))) ∨
    (∃ p, a < p ∧ p < b ∧
      ∀ k, a + k ≤ p → p + k ≤ b → endpointFold cs (p - k) = endpointFold cs (p + k)) := by
  induction cs generalizing a b with
  | nil =>
    left
    refine ⟨a, Or.inl ?_⟩
    intro x hax _
    simp only [endpointFold]
    omega
  | cons c cs ih =>
    by_cases hlow : c ≤ a
    · rcases ih (a - c) (b - c) (by omega) with ⟨y, hinc | hdec⟩ | ⟨q, hq1, hq2, hmir⟩
      · left
        refine ⟨y, Or.inl ?_⟩
        intro x hax hxb
        have habs : absDiff c x = x - c := by unfold absDiff; omega
        simp only [endpointFold, habs]
        have h := hinc (x - c) (by omega) (by omega)
        omega
      · left
        refine ⟨y, Or.inr ?_⟩
        intro x hax hxb
        have habs : absDiff c x = x - c := by unfold absDiff; omega
        simp only [endpointFold, habs]
        have h := hdec (x - c) (by omega) (by omega)
        omega
      · right
        refine ⟨c + q, by omega, by omega, ?_⟩
        intro k hk1 hk2
        have h1 : absDiff c (c + q - k) = q - k := by unfold absDiff; omega
        have h2 : absDiff c (c + q + k) = q + k := by unfold absDiff; omega
        simp only [endpointFold, h1, h2]
        exact hmir k (by omega) (by omega)
    · by_cases hhigh : b ≤ c
      · rcases ih (c - b) (c - a) (by omega) with ⟨y, hinc | hdec⟩ | ⟨q, hq1, hq2, hmir⟩
        · left
          refine ⟨y, Or.inr ?_⟩
          intro x hax hxb
          have habs : absDiff c x = c - x := by unfold absDiff; omega
          simp only [endpointFold, habs]
          have h := hinc (c - x) (by omega) (by omega)
          omega
        · left
          refine ⟨y, Or.inl ?_⟩
          intro x hax hxb
          have habs : absDiff c x = c - x := by unfold absDiff; omega
          simp only [endpointFold, habs]
          have h := hdec (c - x) (by omega) (by omega)
          omega
        · right
          refine ⟨c - q, by omega, by omega, ?_⟩
          intro k hk1 hk2
          have h1 : absDiff c (c - q - k) = q + k := by unfold absDiff; omega
          have h2 : absDiff c (c - q + k) = q - k := by unfold absDiff; omega
          simp only [endpointFold, h1, h2]
          exact (hmir k (by omega) (by omega)).symm
      · right
        refine ⟨c, by omega, by omega, ?_⟩
        intro k hk1 hk2
        have h1 : absDiff c (c - k) = k := by unfold absDiff; omega
        have h2 : absDiff c (c + k) = k := by unfold absDiff; omega
        simp only [endpointFold, h1, h2]

/-- Total weight of a list under a weight function `w : Nat → Nat`. -/
def weightSum (w : Nat → Nat) (xs : List Nat) : Nat :=
  (xs.map w).sum

/-- A list of left-endpoints `x` represents pairwise-disjoint adjacent pairs `{x, x + 1}`
when it is duplicate-free and no two distinct entries differ by `1`. -/
def DisjointAdjPairs (pairs : List Nat) : Prop :=
  pairs.Nodup ∧ ∀ x ∈ pairs, ∀ y ∈ pairs, x ≠ y → x ≠ y + 1 ∧ y ≠ x + 1

private theorem weightSum_filter_add_complement (w : Nat → Nat) (q : Nat → Bool) (xs : List Nat) :
    weightSum w (xs.filter q) + weightSum w (xs.filter (fun x => !(q x))) = weightSum w xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases q x <;> simp only [Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
      weightSum, List.map_cons, List.sum_cons] at ih ⊢ <;> omega

private theorem weightSum_erase_add (w : Nat → Nat) (z : Nat) (ys : List Nat) (hz : z ∈ ys) :
    w z + weightSum w (ys.erase z) = weightSum w ys := by
  induction ys with
  | nil => simp at hz
  | cons y ys ih =>
    by_cases heq : y = z
    · subst heq
      simp [List.erase_cons_head, weightSum]
    · have hz' : z ∈ ys := by
        rcases List.mem_cons.mp hz with rfl | hm
        · exact False.elim (heq rfl)
        · exact hm
      have hbeq : (y == z) = false := beq_false_of_ne heq
      simp only [List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte, weightSum,
        List.map_cons, List.sum_cons]
      have hsub := ih hz'
      unfold weightSum at hsub
      omega

private theorem mem_erase_of_ne {z y : Nat} {ys : List Nat} (hy : y ∈ ys) (hne : y ≠ z) :
    y ∈ ys.erase z := by
  induction ys with
  | nil => simp at hy
  | cons a ys ih =>
    by_cases ha : a = z
    · subst ha
      simp only [List.erase_cons_head]
      rcases List.mem_cons.mp hy with rfl | hm
      · exact False.elim (hne rfl)
      · exact hm
    · have hbeq : (a == z) = false := beq_false_of_ne ha
      simp only [List.erase_cons, hbeq]
      rcases List.mem_cons.mp hy with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (ih hm)

private theorem weightSum_le_of_nodup_subset (w : Nat → Nat) (xs ys : List Nat)
    (hnodup : xs.Nodup) (hsub : ∀ z ∈ xs, z ∈ ys) :
    weightSum w xs ≤ weightSum w ys := by
  induction xs generalizing ys with
  | nil => simp [weightSum]
  | cons x xs ih =>
    have hcons := List.nodup_cons.mp hnodup
    have hxmem : x ∈ ys := hsub x List.mem_cons_self
    have hrest : ∀ z ∈ xs, z ∈ ys.erase x := by
      intro z hz
      have hne : z ≠ x := fun he => hcons.1 (he ▸ hz)
      exact mem_erase_of_ne (hsub z (List.mem_cons_of_mem x hz)) hne
    have hrec := ih (ys.erase x) hcons.2 hrest
    have herase := weightSum_erase_add w x ys hxmem
    simp only [weightSum, List.map_cons, List.sum_cons] at hrec herase ⊢
    omega

private theorem sum_map_le {α : Type} (xs : List α) (f g : α → Nat)
    (hle : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := hle x List.mem_cons_self
    have h2 := ih (fun y hy => hle y (List.mem_cons_of_mem x hy))
    omega

private theorem nodup_map_of_inj_on {α β : Type} (xs : List α) (f : α → β)
    (hnodup : xs.Nodup) (hinj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hcons := List.nodup_cons.mp hnodup
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hcons.2 (fun a ha b hb hab =>
      hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb) hab)⟩
    intro hmem
    obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hmem
    have heq := hinj y (List.mem_cons_of_mem x hy) x List.mem_cons_self hfy
    exact hcons.1 (heq ▸ hy)

/-- Weighted Twin-Admissible / Disjoint-Pair Anti-Adjacency Bound:
on any support list `S` with weights `w` and pairwise-disjoint adjacent pairs
`{x, x + 1} ⊆ S` (`x ∈ pairs`), the total weight accepted by any anti-adjacent
predicate `P` after any endpoint fold `cs` loses at least `min (w x) (w (x + 1))`
on every pair. -/
theorem weighted_antiAdjacent_bound (S pairs : List Nat) (w : Nat → Nat)
    (cs : List Nat) (P : Nat → Prop) [DecidablePred P]
    (hA : DeepBlockEntropy.AntiAdjacent P)
    (hdisj : DisjointAdjPairs pairs)
    (hsub : ∀ x ∈ pairs, x ∈ S ∧ x + 1 ∈ S) :
    weightSum w (S.filter (fun x => decide (P (endpointFold cs x)))) +
      (pairs.map (fun x => min (w x) (w (x + 1)))).sum ≤ weightSum w S := by
  let q : Nat → Bool := fun x => decide (P (endpointFold cs x))
  let loser : Nat → Nat := fun x => if !q x then x else x + 1
  have hloser_spec : ∀ x ∈ pairs, loser x ∈ S.filter (fun y => !(q y)) ∧
      min (w x) (w (x + 1)) ≤ w (loser x) := by
    intro x hx
    have ⟨hx0, hx1⟩ := hsub x hx
    have hnotboth : ¬ (P (endpointFold cs x) ∧ P (endpointFold cs (x + 1))) := by
      rintro ⟨h0, h1⟩
      exact hA _ _ h0 h1 (DeepBlockEntropy.endpointFold_succ_absDiff_eq_one cs x)
    by_cases h0 : P (endpointFold cs x)
    · have h1 : ¬ P (endpointFold cs (x + 1)) := fun h => hnotboth ⟨h0, h⟩
      have hq0 : q x = true := decide_eq_true h0
      have hq1 : q (x + 1) = false := decide_eq_false h1
      have hl : loser x = x + 1 := by simp [loser, hq0]
      rw [hl]
      refine ⟨List.mem_filter.mpr ⟨hx1, by simp [hq1]⟩, Nat.min_le_right _ _⟩
    · have hq0 : q x = false := decide_eq_false h0
      have hl : loser x = x := by simp [loser, hq0]
      rw [hl]
      refine ⟨List.mem_filter.mpr ⟨hx0, by simp [hq0]⟩, Nat.min_le_left _ _⟩
  have hloser_inj : ∀ x ∈ pairs, ∀ y ∈ pairs, loser x = loser y → x = y := by
    intro x hx y hy hEq
    by_cases hxy : x = y
    · exact hxy
    · have ⟨h1, h2⟩ := hdisj.2 x hx y hy hxy
      dsimp only [loser] at hEq
      split at hEq <;> split at hEq <;> omega
  have hnodup : (pairs.map loser).Nodup :=
    nodup_map_of_inj_on pairs loser hdisj.1 hloser_inj
  have hmin_le : (pairs.map (fun x => min (w x) (w (x + 1)))).sum ≤
      weightSum w (pairs.map loser) := by
    unfold weightSum
    rw [List.map_map]
    exact sum_map_le pairs _ _ (fun x hx => (hloser_spec x hx).2)
  have hsub_le : weightSum w (pairs.map loser) ≤ weightSum w (S.filter (fun y => !(q y))) := by
    apply weightSum_le_of_nodup_subset w (pairs.map loser) (S.filter (fun y => !(q y))) hnodup
    intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    exact (hloser_spec x hx).1
  have hsplit := weightSum_filter_add_complement w q S
  change weightSum w (S.filter q) + (pairs.map (fun x => min (w x) (w (x + 1)))).sum ≤ weightSum w S
  omega

/-- Unweighted specialization (`w ≡ 1`): every disjoint adjacent pair in `S` eliminates
at least one element from any anti-adjacent fold preimage. -/
theorem disjoint_adj_pairs_filter_count (S pairs : List Nat)
    (cs : List Nat) (P : Nat → Prop) [DecidablePred P]
    (hA : DeepBlockEntropy.AntiAdjacent P)
    (hdisj : DisjointAdjPairs pairs)
    (hsub : ∀ x ∈ pairs, x ∈ S ∧ x + 1 ∈ S) :
    (S.filter (fun x => decide (P (endpointFold cs x)))).length + pairs.length ≤ S.length := by
  have h := weighted_antiAdjacent_bound S pairs (fun _ => 1) cs P hA hdisj hsub
  have hones : ∀ xs : List Nat, (xs.map (fun _ => 1)).sum = xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih]; omega
  unfold weightSum at h
  have hmin1 : (pairs.map (fun _ => min 1 1)).sum = pairs.length := by
    simpa [Nat.min_self] using hones pairs
  rw [hones, hones, hmin1] at h
  exact h

/-- No three consecutive odd integers `p + 2x, p + 2(x + 1), p + 2(x + 2)` can all be
coprime to `3`. -/
theorem three_no_three_consecutive_coprime (p x : Nat) :
    ¬ (Nat.Coprime (p + 2 * x) 3 ∧ Nat.Coprime (p + 2 * (x + 1)) 3 ∧
       Nat.Coprime (p + 2 * (x + 2)) 3) := by
  rintro ⟨h0, h1, h2⟩
  have hmod : ∀ n, Nat.Coprime n 3 → n % 3 ≠ 0 := by
    intro n hc h0
    have hd : 3 ∣ n := Nat.dvd_of_mod_eq_zero h0
    have hg : 3 ∣ Nat.gcd n 3 := Nat.dvd_gcd hd (Nat.dvd_refl 3)
    have hgcd : Nat.gcd n 3 = 1 := hc
    rw [hgcd] at hg
    have hle := Nat.le_of_dvd (by decide : 0 < 1) hg
    omega
  have m0 := hmod _ h0
  have m1 := hmod _ h1
  have m2 := hmod _ h2
  omega

/-- Whenever a set `S` contains no three consecutive integers (as holds for every wheel
modulus `W` divisible by `3`), any duplicate-free list of adjacent pairs in `S` is
automatically pairwise disjoint. -/
theorem disjointAdjPairs_of_no_three_consecutive (S pairs : List Nat)
    (hnodup : pairs.Nodup)
    (hsub : ∀ x ∈ pairs, x ∈ S ∧ x + 1 ∈ S)
    (hno3 : ∀ x, ¬ (x ∈ S ∧ x + 1 ∈ S ∧ x + 2 ∈ S)) :
    DisjointAdjPairs pairs := by
  refine ⟨hnodup, ?_⟩
  intro x hx y hy _
  constructor
  · intro heq
    subst heq
    exact hno3 y ⟨(hsub y hy).1, (hsub y hy).2, (hsub (y + 1) hx).2⟩
  · intro heq
    subst heq
    exact hno3 x ⟨(hsub x hx).1, (hsub x hx).2, (hsub (x + 1) hy).2⟩

end Conjecture.OrigamiFold
