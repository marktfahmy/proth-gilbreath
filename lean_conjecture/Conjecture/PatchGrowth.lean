import Conjecture.Extremal

namespace Conjecture.PatchGrowth

/-- A pair records the depth traversed backwards and the width required
in the original interval. Widths in this file are numbers of steps. -/
def box (F : Nat) : Nat → Nat × Nat
  | 0 => (0,F)
  | k+1 =>
    let (e,f) := box F k
    (2*e+f,2*(e+f)+F)

def Mixing (a : Nat → Nat) (r i n F u : Nat) : Prop :=
  ∀ j, i ≤ j → j+F ≤ i+n →
    (∃ l, j ≤ l ∧ l ≤ j+F ∧ 0 < d a r l ∧ d a r l < u) ∧
    (∃ h, j ≤ h ∧ h ≤ j+F ∧ u ≤ d a r h)

/-- Uniform oscillation in the target forces a whole net of higher
ancestors. The radius and amplitude increment are independent. -/
theorem amplification (a : Nat → Nat) (r i n F u : Nat) (mix : Mixing a r i n F u) :
    ∀ k j, i ≤ j → j+(box F k).2 ≤ i+n → (box F k).1 ≤ r →
      ∃ p, j ≤ p ∧ p ≤ j+(box F k).2+(box F k).1 ∧
        u+k ≤ d a (r-(box F k).1) p := by
  intro k
  induction k with
  | zero =>
    intro j lo hi _
    simpa [box] using (mix j lo hi).2
  | succ k ih =>
    obtain ⟨e,f,b⟩ : ∃ e f, box F k = (e,f) := ⟨_,_,rfl⟩
    simp only [box,b] at ih ⊢
    intro j lo hi depth
    let E := 2*e+f
    let W := 2*(e+f)+F
    let y := d a (r-E)
    let M := u+k
    have past (p : Nat) : d y (e+f) p = d a (r-e) p := by
      unfold y E
      rw [← d_restart,show r-(2*e+f)+(e+f)=r-e by omega]
    obtain ⟨l,lp,lq,pl,small⟩ :=
      (mix (j+(e+f)) (by omega) (by omega)).1
    apply Classical.byContradiction
    intro absent
    have cap : ∀ p, j ≤ p → p ≤ j+W+E → y p ≤ M := by
      intro p l1 l2
      apply Nat.le_of_not_gt
      intro bad
      exact absent ⟨p,l1,l2,bad⟩
    have pair : ∀ z, l ≤ z → z ≤ l+E → y z = 0 ∨ y z = M := by
      intro z zl zu
      let x := z-(e+f)
      have xl : j ≤ x := by unfold x; omega
      have xu : x+f ≤ j+W := by unfold x W E at *; omega
      obtain ⟨p,hp,ph,big⟩ := ih x (by omega) (by unfold W at xu; omega) (by omega)
      have hc : ∀ b, p ≤ b → b ≤ p+(e+f) → y b ≤ M := by
        intro v l1 l2; apply cap; · omega
        unfold E; omega
      have cm := cone_cap y (e+f) p M hc
      have hit : d y (e+f) p = M := Nat.le_antisymm cm (by rw [past]; exact big)
      exact extremal_seeds y (e+f) p M hc hit z (by unfold x at *; omega)
        (by unfold x at *; omega)
    have zeroOrM := extremal_pascal_value y E l M pair
    have eq : d y E l = d a r l := by
      unfold y E; rw [← d_restart,Nat.sub_add_cancel depth]
    rw [eq] at zeroOrM
    have endp : d a r l = 0 ∨ d a r l = M := by
      generalize weightedWindow _ _ _ = x at zeroOrM
      rcases show x%2=0 ∨ x%2=1 by omega with h | h
      · left; simpa [h] using zeroOrM
      · right; simpa [h] using zeroOrM
    unfold M at endp; omega

end Conjecture.PatchGrowth
