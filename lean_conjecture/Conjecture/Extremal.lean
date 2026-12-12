import Conjecture.Pascal
import Conjecture.Edge

namespace Conjecture

def topIndicator (M : Nat) (a : Nat → Nat) (j : Nat) : Nat :=
  if a j = M then 1 else 0

theorem cone_cap (a : Nat → Nat) (s i M : Nat)
    (hc : ∀ j, i ≤ j → j ≤ i+s → a j ≤ M) : d a s i ≤ M := by
  obtain ⟨j,c,path,hpath⟩ := exists_surviving_path a s i
  obtain ⟨hl,hr⟩ := path_endpoint path
  have := hc j hl hr
  omega

/-- If consecutive differences are all zero or maximal, adjacent seeds agree
about belonging to the two endpoints of the amplitude interval. -/
theorem extremal_chain (a : Nat → Nat) (s i M : Nat)
    (cap : ∀ j, i ≤ j → j ≤ i+s → a j ≤ M)
    (edges : ∀ j, i ≤ j → j < i+s →
      absDiff (a j) (a (j+1)) = 0 ∨ absDiff (a j) (a (j+1)) = M) :
    ∀ j, i ≤ j → j ≤ i+s → ((a j = 0 ∨ a j = M) ↔ (a i = 0 ∨ a i = M)) := by
  have step (t : Nat) (ht : t < s) :
      (a (i+t+1) = 0 ∨ a (i+t+1) = M) ↔ (a (i+t) = 0 ∨ a (i+t) = M) := by
    have hl := cap (i+t) (by omega) (by omega)
    have hr := cap (i+t+1) (by omega) (by omega)
    have he := edges (i+t) (by omega) (by omega)
    unfold absDiff at he
    omega
  have along : ∀ t, t ≤ s → ((a (i+t) = 0 ∨ a (i+t) = M) ↔ (a i = 0 ∨ a i = M)) := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      exact (step t (by omega)).trans (ih (by omega))
  intro j hj hk
  have he : i + (j-i) = j := by omega
  simpa only [he] using along (j-i) (by omega)

theorem extremal_seeds (a : Nat → Nat) (s i M : Nat)
    (cap : ∀ j, i ≤ j → j ≤ i+s → a j ≤ M) (top : d a s i = M) :
    ∀ j, i ≤ j → j ≤ i+s → a j = 0 ∨ a j = M := by
  induction s generalizing a i with
  | zero =>
    intro j hj hk
    have he : j = i := by omega
    subst j
    exact Or.inr top
  | succ s ih =>
    have bcap : ∀ j, i ≤ j → j ≤ i+s → d a 1 j ≤ M := by
      intro j hj hk
      have hl := cap j hj (by omega)
      have hr := cap (j+1) (by omega) (by omega)
      change absDiff (a j) (a (j+1)) ≤ M
      unfold absDiff
      omega
    have btop : d (d a 1) s i = M := by
      rw [← d_restart]
      simpa only [Nat.add_comm 1 s] using top
    have edges := ih (d a 1) i bcap btop
    have chain := extremal_chain a (s+1) i M cap (fun j hj hk => edges j hj (by omega))
    obtain ⟨j,c,path,hp⟩ := exists_surviving_path a (s+1) i
    obtain ⟨hl,hr⟩ := path_endpoint path
    have hj := cap j hl hr
    have hi := (chain j hl hr).mp (Or.inr (by omega))
    exact fun k hk hlast => (chain k hk hlast).mpr hi

theorem scaled_cone (a b : Nat → Nat) (s i M : Nat)
    (hs : ∀ j, i ≤ j → j ≤ i+s → a j = M * b j) : d a s i = M * d b s i := by
  induction s generalizing i with
  | zero => exact hs i (by omega) (by omega)
  | succ s ih =>
    have hl := ih i (fun j hj hk => hs j hj (by omega))
    have hr := ih (i+1) (fun j hj hk => hs j (by omega) (by omega))
    simp only [d, hl, hr, absDiff, ← Nat.mul_sub_left_distrib, Nat.mul_add]

theorem extremal_pascal_value (a : Nat → Nat) (s i M : Nat)
    (ends : ∀ j, i ≤ j → j ≤ i+s → a j = 0 ∨ a j = M) :
    d a s i = M * (weightedWindow (pascalWeights s) (topIndicator M a) i % 2) := by
  have same : ∀ j, i ≤ j → j ≤ i+s → a j = M * topIndicator M a j := by
    intro j hj hk
    rcases ends j hj hk with h | h
    · unfold topIndicator
      split
      · next hc => rw [Nat.mul_one]; exact hc
      · rw [Nat.mul_zero]; exact h
    · simp [topIndicator, h]
  have bin : d (topIndicator M a) s i ≤ 1 := by
    apply binary_cone
    intro j _ _
    unfold topIndicator
    split <;> decide
  rw [scaled_cone a (topIndicator M a) s i M same, ← binomial_parity]
  have hmod : d (topIndicator M a) s i % 2 = d (topIndicator M a) s i := by omega
  rw [hmod]

/-- Exact extremum test on a bounded light cone, including its parity condition. -/
theorem extremal_iff (a : Nat → Nat) (s i M : Nat) (hM : 0 < M)
    (cap : ∀ j, i ≤ j → j ≤ i+s → a j ≤ M) :
    d a s i = M ↔
      (∀ j, i ≤ j → j ≤ i+s → a j = 0 ∨ a j = M) ∧
      weightedWindow (pascalWeights s) (topIndicator M a) i % 2 = 1 := by
  constructor
  · intro ht
    have he := extremal_seeds a s i M cap ht
    refine ⟨he, ?_⟩
    have hv := extremal_pascal_value a s i M he
    by_cases hz : weightedWindow (pascalWeights s) (topIndicator M a) i % 2 = 0
    · rw [hz, Nat.mul_zero] at hv
      omega
    · omega
  · rintro ⟨he, hp⟩
    rw [extremal_pascal_value a s i M he, hp, Nat.mul_one]

theorem interior_marker (a : Nat → Nat) (s i M : Nat)
    (hc : ∀ j, i ≤ j → j ≤ i+s → a j ≤ M)
    (hm : ∃ j, i ≤ j ∧ j ≤ i+s ∧ 0 < a j ∧ a j < M) : d a s i < M := by
  have hcap := cone_cap a s i M hc
  obtain ⟨j,hl,hr,hpos,hlt⟩ := hm
  by_cases he : d a s i = M
  · have := extremal_seeds a s i M hc he j hl hr
    omega
  · omega

theorem ternary_marker (a : Nat → Nat) (s i : Nat)
    (hc : ∀ j, i ≤ j → j ≤ i+s → a j ≤ 2)
    (hm : ∃ j, i ≤ j ∧ j ≤ i+s ∧ a j = 1) : d a s i ≤ 1 := by
  obtain ⟨j,hl,hr,hj⟩ := hm
  have := interior_marker a s i 2 hc ⟨j,hl,hr,by omega,by omega⟩
  omega

theorem permanent_ternary_marker (a : Nat → Nat) (ha : a 0 = 1)
    (hc : ∀ j, a j ≤ 2) : ∀ s, d a s 0 ≤ 1 :=
  fun s => ternary_marker a s 0 (fun j _ _ => hc j) ⟨0, by omega, by omega, ha⟩

end Conjecture
