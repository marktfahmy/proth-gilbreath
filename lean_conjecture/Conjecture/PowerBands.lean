import Conjecture.MarkerSquares
import Conjecture.OddSegmentMass

namespace Conjecture.PowerBands
open MeshContent RecordLoss GreedyFootprint RootLyapunov RankObstructions OddSegmentMass

private theorem down (a : Nat → Nat) (s r t : Nat) (le : r ≤ t) (fit : t ≤ s) :
    value a s t ≤ value a s r := by
  have z := (leaf_bounds (d a r) (t-r) (pathColumn a s t)).2.2
  rw [← d_restart, show r+(t-r)=t by omega, ← path_restart a s r t le fit] at z
  exact z

/-- Exclude just one candidate common divisor on each aligned rectangle. -/
def Break (a : Nat → Nat) (s u v q : Nat) : Prop :=
  ∃ b W B, 0 < W ∧ u ≤ b ∧ b+B+2*W ≤ v ∧
    ∀ j, j*W+W+b+B ≤ s →
      ¬ (∀ t i, t < B → i < W → q ∣ d a (b+t) (j*W+i))

theorem move (a : Nat → Nat) (s u v q : Nat) (fit : v ≤ s)
    (early : value a s u ≤ q) (test : Break a s u v q) : value a s v < q := by
  obtain ⟨b,W,B,pos,ub,bv,test⟩ := test
  apply Nat.lt_of_not_ge
  intro ge
  have mid := down a s u b ub (by omega)
  have late := down a s b v (by omega) fit
  obtain ⟨j,inside,all⟩ := MarkerSquares.rectangle a s b v W B pos bv fit (by omega)
  rw [show value a s v=q by omega] at all
  exact test j inside all

/-- Unequal tests in a descending order, also allowing pauses and gaps.
The exclusion at one band need only address the current ceiling. -/
theorem scheduled (a : Nat → Nat) (s n : Nat) (r H : Nat → Nat)
    (fit : r n ≤ s) (cap : value a s (r 0) ≤ H 0)
    (order : ∀ i, i < n → r i ≤ r (i+1))
    (test : ∀ i, i < n → ∀ q, H (i+1) < q → q ≤ H i → Break a s (r i) (r (i+1)) q)
    (pace : ∀ i, i < n → H i ≤ H (i+1)+1) :
    value a s (r n) ≤ H n := by
  induction n with
  | zero => exact cap
  | succ n ih =>
    have h := ih (by have := order n (by omega); omega)
      (fun i hi => order i (by omega)) (fun i hi => test i (by omega))
      (fun i hi => pace i (by omega))
    have h' := down a s _ _ (order n (by omega)) fit
    by_cases e : H (n+1) < H n
    · have := move a s _ _ _ fit h (test n (by omega) _ e (Nat.le_refl _))
      have := pace n (by omega)
      omega
    · omega

/-- Bounded markers need only be positive. Conclusion at an intermediate cut
of the original path, with no height restriction on the rest of that row. -/
theorem low_cut (a : Nat → Nat) (s n B : Nat) (r : Nat → Nat)
    (fit : r n ≤ s) (order : ∀ i, i < n → r i ≤ r (i+1))
    (test : ∀ i, i < n → ∀ q, B < q → Break a s (r i) (r (i+1)) q) :
    value a s (r n) ≤ B ∨ value a s (r n) + n ≤ value a s (r 0) := by
  induction n with
  | zero => exact Or.inr (Nat.le_refl _)
  | succ n ih =>
    have uv := order n (by omega)
    have h := ih (by omega) (fun i hi => order i (by omega))
      (fun i hi => test i (by omega))
    have d := down a s _ _ uv fit
    by_cases e : B < value a s (r n)
    · have := move a s _ _ _ fit (Nat.le_refl _) (test n (by omega) _ e)
      omega
    · omega

private theorem odd_factor (q m : Nat) (odd : q%2=1) (dv : q ∣ 2^m) : q ≤ 1 := by
  induction m with
  | zero => exact Nat.le_of_dvd (by decide : 0 < 2^0) dv
  | succ m ih =>
    apply ih
    obtain ⟨x,h⟩ := dv
    rw [Nat.pow_succ] at h
    have p := congrArg (fun y => y%2) h
    simp [Nat.mul_mod, odd] at p
    refine ⟨x/2, ?_⟩
    have t := congrArg (fun y => q*y) (show x=x/2*2 by omega)
    simp only [← Nat.mul_assoc] at t
    omega

/-- A square can contain several markers with gcd dividing a power of two.
The square need only fit somewhere in the paid base cone. -/
theorem odd_drop (a : Nat → Nat) (s r k b W B : Nat) (pos : 0 < W)
    (fit : r+k ≤ s) (rb : r ≤ b) (space : b+B+2*W ≤ r+k)
    (high : 2 ≤ d a s 0)
    (mass : 0 < ones a r (pathColumn a s (r+k)) (k+1))
    (gcd : ∀ j, j*W+W+b+B ≤ s → ∀ q,
      (∀ t i, t < B → i < W → q ∣ d a (b+t) (j*W+i)) → ∃ m, q ∣ 2^m) :
    value a s (r+k) < value a s r := by
  have h := down a s r (r+k) (by omega) fit
  apply Nat.lt_of_not_ge
  intro ge
  have eq : value a s (r+k) = value a s r := by omega
  have p := paid_of_equal a s r k fit mass eq
  have odd := p.2.1
  have lo := down a s (r+k) s fit (Nat.le_refl _)
  have top : value a s s = d a s 0 := by
    unfold value
    rw [show pathColumn a s s = 0 by have := pathColumn_fit a s s; omega]
  have hi := down a s r b rb (by omega)
  have late := down a s b (r+k) (by omega) fit
  obtain ⟨j,inside,all⟩ := MarkerSquares.rectangle a s b (r+k) W B pos space fit (by omega)
  obtain ⟨m,dv⟩ := gcd j inside _ all
  rw [eq] at dv
  have := odd_factor _ m odd dv
  omega

end Conjecture.PowerBands
