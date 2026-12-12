import Conjecture.Extremal
import Conjecture.Bridge

namespace Conjecture

/-- A proof tree built solely from input bounds and the linear parity field.
Each positive-width block may preserve its cap or lower it by one. -/
inductive CapProof (a : Nat → Nat) : Nat → Nat → Nat → Prop
  | seed (i M) (bound : a i ≤ M) : CapProof a 0 i M
  | propagate (r t i M) (width : 0 < t)
      (parents : ∀ j, i ≤ j → j ≤ i+t → CapProof a r j M) :
      CapProof a (r+t) i M
  | lowerEven (r t i M j) (width : 0 < t)
      (parents : ∀ k, i ≤ k → k ≤ i+t → CapProof a r k (M+1))
      (left : i ≤ j) (right : j ≤ i+t) (even : (M+1)%2 = 0)
      (odd : bitRow a r j = 1) : CapProof a (r+t) i M
  | lowerWithWitness (r t i M j) (width : 0 < t)
      (parents : ∀ k, i ≤ k → k ≤ i+t → CapProof a r k (M+1))
      (left : i ≤ j) (right : j ≤ i+t)
      (smaller : CapProof a r j M) (odd : bitRow a r j = 1) :
      CapProof a (r+t) i M

theorem capProof_sound {a r i M} (cert : CapProof a r i M) : d a r i ≤ M := by
  induction cert with
  | seed _ _ bound => exact bound
  | propagate r t i M _ _ ih =>
    rw [d_restart]
    exact cone_cap _ _ _ _ ih
  | lowerEven r t i M j _ _ hl hr he ho ih =>
    rw [bitRow_exact] at ho
    have bound := ih j hl hr
    have h := interior_marker (d a r) t i (M+1) ih ⟨j, hl, hr, by omega, by omega⟩
    rw [d_restart]
    omega
  | lowerWithWitness r t i M j _ _ hl hr _ ho ih hj =>
    rw [bitRow_exact] at ho
    have h := interior_marker (d a r) t i (M+1) ih ⟨j, hl, hr, by omega, by omega⟩
    rw [d_restart]
    omega

theorem gilbreath_of_multiscale_caps (H : ∀ s, CapProof h1 s 0 1) : GilbreathConjecture :=
  gilbreath_iff_boundary.mpr (fun s => capProof_sound (H s))

theorem gilbreath_of_below_and_multiscale_caps (X : Nat) (pre : GilbreathBelow X)
    (tail : ∀ s, primeCountBelow X ≤ s+2 → CapProof h1 s 0 1) : GilbreathConjecture :=
  gilbreath_of_below_and_tail X pre (fun s hs => capProof_sound (tail s hs))

/-- On an early row the target cone is ternary and has at least one interior marker. -/
def TernaryCut (s : Nat) : Prop :=
  ∃ r t, r+t=s ∧ r≤t ∧ (∀ j, j≤t → h r j ≤ 2) ∧ ∃ j, j≤t ∧ h r j = 1

theorem boundary_of_ternaryCut {s} (H : TernaryCut s) : h s 0 ≤ 1 := by
  obtain ⟨r,t,rfl,_,bounds,j,hj,mark⟩ := H
  change d h1 (r+t) 0 ≤ 1
  rw [d_restart]
  exact ternary_marker (h r) t 0 (by simpa using bounds) ⟨j, Nat.zero_le _, by simpa using hj, mark⟩

theorem gilbreath_of_below_and_ternary_cuts (X : Nat) (pre : GilbreathBelow X)
    (tail : ∀ s, primeCountBelow X ≤ s+2 → TernaryCut s) : GilbreathConjecture :=
  gilbreath_of_below_and_tail X pre (fun s hs => boundary_of_ternaryCut (tail s hs))

theorem not_gilbreath_of_two_valued_cut (r t M : Nat) (high : 2 ≤ M)
    (twoValued : ∀ j, j ≤ t → h r j = 0 ∨ h r j = M)
    (phase : weightedWindow (pascalWeights t) (topIndicator M (h r)) 0 % 2 = 1) :
    ¬ GilbreathConjecture := by
  have eq := extremal_pascal_value (h r) t 0 M (by simpa using twoValued)
  rw [phase, Nat.mul_one] at eq
  intro hg
  have bound := gilbreath_iff_boundary.mp hg (r+t)
  change d h1 (r+t) 0 ≤ 1 at bound
  rw [d_restart] at bound
  change d (h r) t 0 ≤ 1 at bound
  omega

theorem ternary_cut_exact (r t : Nat) (bounds : ∀ j, j ≤ t → h r j ≤ 2) :
    h (r+t) 0 ≤ 1 ↔
      (∃ j, j ≤ t ∧ h r j = 1) ∨
      weightedWindow (pascalWeights t) (topIndicator 2 (h r)) 0 % 2 = 0 := by
  have cap : ∀ j, 0 ≤ j → j ≤ 0+t → h r j ≤ 2 := by simpa using bounds
  have iffMax := extremal_iff (h r) t 0 2 (by decide) cap
  have bnd := cone_cap (h r) t 0 2 cap
  change d h1 (r+t) 0 ≤ 1 ↔ _
  rw [d_restart]
  change d (h r) t 0 ≤ 1 ↔ _
  constructor
  · intro hb
    by_cases marker : ∃ j, j ≤ t ∧ h r j = 1
    · exact Or.inl marker
    · right
      have ends : ∀ j, 0 ≤ j → j ≤ 0+t → h r j = 0 ∨ h r j = 2 := by
        intro j _ hj
        have hj' : j ≤ t := by omega
        have := bounds j hj'
        have hn : h r j ≠ 1 := fun e => marker ⟨j,hj',e⟩
        omega
      by_cases hphase : weightedWindow (pascalWeights t) (topIndicator 2 (h r)) 0 % 2 = 1
      · have := iffMax.mpr ⟨ends,hphase⟩; omega
      · omega
  · rintro (⟨j,hj,hm⟩ | hz)
    · exact ternary_marker (h r) t 0 cap ⟨j, Nat.zero_le _, by omega, hm⟩
    · by_cases he : d (h r) t 0 = 2
      · have := (iffMax.mp he).2; omega
      · omega

end Conjecture
