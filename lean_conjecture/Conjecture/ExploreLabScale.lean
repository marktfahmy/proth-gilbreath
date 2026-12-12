import Conjecture.Edge

namespace Conjecture.ExploreLab

/-- Zero insertion with stride q. -/
def Dilated (a b : Nat → Nat) (q : Nat) : Prop :=
  (∀ i, b (q*i) = a i) ∧ ∀ j, ¬ q ∣ j → b j = 0

private theorem twice {a b : Nat → Nat} (h : Dilated a b 2) (k : Nat) :
    Dilated (d a k) (d b (2*k)) 2 := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Nat.mul_succ]
    constructor
    · intro i
      change absDiff (absDiff (d b (2*k) (2*i)) (d b (2*k) (2*i+1)))
        (absDiff (d b (2*k) (2*i+1)) (d b (2*k) (2*i+2))) = absDiff (d a k i) (d a k (i+1))
      rw [ih.1 i,ih.2 (2*i+1) (by omega),← Nat.mul_succ, ih.1 (i+1)]
      simp [absDiff]
    · intro j hj
      change absDiff (absDiff (d b (2*k) j) (d b (2*k) (j+1)))
        (absDiff (d b (2*k) (j+1)) (d b (2*k) (j+2))) = 0
      rw [ih.2 j hj,ih.2 (j+2) (by omega)]
      simp [absDiff]

private theorem compose {a b c : Nat → Nat} {m n : Nat}
    (h : Dilated a b m) (g : Dilated b c n) : Dilated a c (n*m) := by
  constructor
  · intro i
    rw [Nat.mul_assoc,g.1,h.1]
  · intro j hj
    by_cases h' : n ∣ j
    · obtain ⟨i,rfl⟩ := h'
      rw [g.1]
      exact h.2 _ (fun e => hj (Nat.mul_dvd_mul_left _ e))
    exact g.2 _ h'

/-- Exact nonlinear space-time scaling for every alphabet, at arbitrary
dyadic dilations. The integer values on the sampled lattice are unchanged. -/
theorem dyadic_dilation {a b : Nat → Nat} {w : Nat}
    (h : Dilated a b (2^w)) (k : Nat) :
    Dilated (d a k) (d b (2^w*k)) (2^w) := by
  induction w generalizing b with
  | zero =>
    have e : b = a := by funext i; simpa using h.1 i
    subst b
    simp [Dilated]
  | succ w ih =>
    rw [Nat.pow_succ,Nat.mul_comm _ 2] at h ⊢
    let c (i : Nat) := b (2*i)
    have l : Dilated a c (2^w) := by
      constructor
      · intro i
        unfold c
        rw [← Nat.mul_assoc,h.1]
      · intro i hi
        exact h.2 _ (fun e => hi (Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 2) e))
    have r : Dilated c b 2 := by
      refine ⟨fun _ => rfl,?_⟩
      intro j hj
      exact h.2 _ (fun e => hj (Nat.dvd_trans (Nat.dvd_mul_right _ _) e))
    rw [Nat.mul_assoc]
    exact compose (ih l) (twice r (2^w*k))

end Conjecture.ExploreLab
