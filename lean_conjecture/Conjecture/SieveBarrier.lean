import Conjecture.Residues
import Conjecture.Bridge

namespace Conjecture

/-- The exact local divisor test, including small primes dividing the wheel. -/
def PassesWheel (W : Nat) (a : Nat → Nat) : Prop :=
  ∀ n q, IsPrime q → q ∣ W → q ∣ a n → a n = q

theorem finite_wheel_and_tail_obstruction (W X : Nat) (hW : 0 < W) :
    ∃ m a, primeCountBelow X ≤ m ∧ 2 ≤ m ∧
      (∀ i, i < m → a i = nthPrime i) ∧
      (∀ k, k < primeCountBelow X → d a k 0 = d nthPrime k 0) ∧
      (∀ i, a i % W = nthPrime i % W) ∧ PassesWheel W a ∧
      (∀ i, m ≤ i → a (i+1)-a i = nthPrime (i+1)-nthPrime i) ∧
      (∀ i, a i < a (i+1)) ∧ 1 < d a m 0 := by
  let m := max (W+2) (primeCountBelow X)
  obtain ⟨jump, prefixEq, residues, gaps, inc, bad⟩ :=
    Obstruction.termwise_congruence_obstruction W m hW
  refine ⟨m, Obstruction.shiftedTail W m jump, by dsimp [m]; omega,
    by dsimp [m]; omega, prefixEq, ?_, residues, ?_, gaps, inc, bad⟩
  · intro k hk
    apply Obstruction.triangle_congr
    intro j _ hj
    exact prefixEq j (by dsimp [m]; omega)
  · intro n q hq hqW hqa
    have residue := congrArg (fun x => x%q) (residues n)
    simp only [Nat.mod_mod_of_dvd _ hqW] at residue
    have hdiv : q ∣ nthPrime n :=
      Nat.dvd_of_mod_eq_zero (residue ▸ Nat.mod_eq_zero_of_dvd hqa)
    have he : q = nthPrime n := ((nthPrime_prime n).2 q hdiv).resolve_left (by have := hq.1; omega)
    have hw := Nat.le_of_dvd hW hqW
    have hn := nthPrime_lower n
    have hnm : n < m := by dsimp [m]; omega
    rw [prefixEq n hnm, he]

/-- The complete indexed odd-prime residue word modulo four occurs in both
a successful and a failing increasing sequence, with the prescribed start. -/
theorem same_mod_four_opposite_outcomes (m : Nat) (hm : 2 ≤ m) :
    ∃ good bad : Nat → Nat,
      good 0 = 2 ∧ good 1 = 3 ∧ bad 0 = 2 ∧ bad 1 = 3 ∧
      (∀ i, good i < good (i+1)) ∧ (∀ i, bad i < bad (i+1)) ∧
      (∀ i, good i % 4 = nthPrime i % 4 ∧ bad i % 4 = nthPrime i % 4) ∧
      (∀ k, 1 ≤ k → d good k 0 = 1) ∧
      (∀ i, i < m → bad i = nthPrime i) ∧ 1 < d bad m 0 := by
  obtain ⟨safeResidue, safeInc, safe⟩ := safe_mod_four_model
  obtain ⟨u, agree, residue, _, inc, fail⟩ :=
    Obstruction.termwise_congruence_obstruction 4 m (by decide)
  exact ⟨_, _, rfl, rfl, (agree 0 (by omega)).trans nthPrime_zero,
    (agree 1 (by omega)).trans nthPrime_one, safeInc, inc,
    fun i => ⟨safeResidue i, residue i⟩, safe, agree, fail⟩

end Conjecture
