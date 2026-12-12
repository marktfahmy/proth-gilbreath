import Conjecture.ExploreNewton
import Conjecture.SublinearCap

namespace Conjecture.BendWindows
open ExploreNewton

/-- If a segment has no events then the base vanishes away from the
observed position. A nonzero observation must stay on the same edge. -/
theorem quiet (a p : Nat → Nat) (t n : Nat)
    (move : ∀ i, t ≤ i → i ≤ t+n → p (i+1) ≤ p i ∧ p i ≤ p (i+1)+1)
    (calm : ∀ i, t ≤ i → i < t+n → event a p i = 0) :
    let l := p (t+n+1)
    let b := p (t+1)
    l ≤ b ∧ b ≤ l+n ∧
    (d a (t+1) b % 2 = 0 ∨ (b = l ∧ p t = b) ∨ (b = l+n ∧ p t = b+1)) ∧
    ∀ i, l ≤ i → i ≤ l+n → i ≠ b → d a (t+1) i % 2 = 0 := by
  induction n generalizing t with
  | zero =>
    dsimp
    have := move t (by omega) (by omega)
    refine ⟨by omega,by omega,by omega,?_⟩
    intro i lo hi ne
    omega
  | succ n ih =>
    obtain ⟨lo,hi,edge,zeros⟩ := ih (t+1) (fun i l h => move i (by omega) (by omega))
      (fun i l h => calm i (by omega) (by omega))
    simp only [show t+1+n+1=t+(n+1)+1 by omega, show t+1+1=t+2 by omega] at lo hi edge zeros
    have ht := move t (by omega) (by omega)
    have ht' := move (t+1) (by omega) (by omega)
    rw [show t+1+1=t+2 by omega] at ht'
    have chain := calm t (by omega) (by omega)
    simp [event] at chain
    dsimp
    have dd (i : Nat) :
        (d a (t+1) i % 2 + d a (t+1) (i+1) % 2) % 2 = d a (t+2) i % 2 :=
      (absDiff_bit (d a (t+1) i) (d a (t+1) (i+1))).symm
    refine ⟨by omega,by omega,by omega,?_⟩
    let l := p (t+(n+1)+1)
    let b := p (t+1)
    have prop (j : Nat) (lj : l ≤ j) (hj : j < l+n+1) :
        d a (t+2) j % 2 = 0 ∨ (j = b ∧ b = l) ∨ (j+1 = b ∧ b = l+n+1) := by
      by_cases eq : j = p (t+2)
      · subst j
        unfold l b at *
        omega
      exact Or.inl (zeros j (by unfold l at *; omega) (by unfold l at *; omega) eq)
    have left (k : Nat) (fit : l+k+1 ≤ b) : d a (t+1) (b-(k+1)) % 2 = 0 := by
      have step := prop (b-(k+1)) (by omega) (by omega)
      have pair := dd (b-(k+1))
      rw [show b-(k+1)+1=b-k by omega] at pair
      induction k with
      | zero =>
        simp only [Nat.sub_zero] at pair
        by_cases eq : b-(0+1) = p (t+2)
        · rw [← eq] at chain
          unfold b at *
          omega
        have := zeros (b-(0+1)) (by unfold b l at *; omega) (by unfold b l at *; omega) eq
        unfold b l at *
        omega
      | succ k hk =>
        have h := hk (by omega) (prop _ (by omega) (by omega)) (by
          have eq := dd (b-(k+1))
          rwa [show b-(k+1)+1=b-k by omega] at eq)
        omega
    have right (k : Nat) (fit : b+k+1 ≤ l+n+1) : d a (t+1) (b+k+1) % 2 = 0 := by
      induction k with
      | zero =>
        simp only [Nat.add_zero] at *
        have step := prop b (by unfold b l; omega) (by omega)
        have pair := dd b
        by_cases eq : b = p (t+2)
        · rw [← eq] at chain
          unfold b at *
          omega
        have := zeros b (by unfold b l at *; omega) (by unfold b l at *; omega) eq
        unfold b l at *
        omega
      | succ k hk =>
        have step := prop (b+(k+1)) (by unfold b l; omega) (by omega)
        have pair := dd (b+(k+1))
        rw [← Nat.add_assoc b k 1] at pair step ⊢
        have h := hk (by omega)
        omega
    intro i li ui ne
    change l ≤ i at li
    change i ≤ l+(n+1) at ui
    change i ≠ b at ne
    rcases Nat.lt_or_gt_of_ne ne with e|e
    · have z := left (b-i-1) (by omega)
      rwa [show b-(b-i-1+1)=i by omega] at z
    · have z := right (i-b-1) (by omega)
      rwa [show b+(i-b-1)+1=i by omega] at z


/-- A quiet segment gives an actual period after the current column.
This does not require the path to finish on the boundary. -/
theorem segment_period (p : Nat → Nat) (t n : Nat)
    (move : ∀ i, t ≤ i → i ≤ t+n → p (i+1) ≤ p i ∧ p i ≤ p (i+1)+1)
    (calm : ∀ i, t ≤ i → i < t+n → event h1 p i = 0) :
    ∃ w, t+2 ≤ 2^w ∧ 2^w ≤ 2*t+3 ∧
      ∀ i, p (t+n+1) < i → i+2^w ≤ p (t+n+1)+t+n+1 →
        nthPrime (i+1)%4 = nthPrime (i+2^w+1)%4 := by
  obtain ⟨w,l,u⟩ := SublinearCap.exists_pow2_between (t+2) (by omega)
  obtain ⟨_,_,edge,zeros⟩ := quiet h1 p t n move calm
  refine ⟨w, l, by omega, ?_⟩
  intro i li hi
  apply ShallowPrimes.even_block_prime_period (t+1) i w l
  intro j hj
  by_cases eq : i+j = p (t+1)
  · rw [eq]
    change d h1 (t+1) (p (t+1)) % 2 = 0
    omega
  exact zeros (i+j) (by omega) (by omega) eq

end Conjecture.BendWindows
