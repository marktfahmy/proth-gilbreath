import Conjecture.Bridge
import Gilbreath.Problem

namespace Conjecture

theorem sweep_prime_iff (n : Nat) : Gilbreath.Problem.Prime n ↔ IsPrime n :=
  Gilbreath.Problem.prime_iff_divisors n

theorem sweep_primesBelow_eq (X : Nat) : Gilbreath.Problem.primesBelow X = primesBelow X := by
  apply List.filter_congr
  intro n _
  by_cases hp : IsPrime n
  · simp [hp, (sweep_prime_iff n).mpr hp]
  · have hs : ¬ Gilbreath.Problem.Prime n := fun hn => hp ((sweep_prime_iff n).mp hn)
    simp [hp, hs]

theorem sweep_primeCount_eq (X : Nat) :
    Gilbreath.Problem.primeCount X = primeCountBelow X := by
  unfold Gilbreath.Problem.primeCount primeCountBelow
  rw [sweep_primesBelow_eq]

theorem sweep_row_eq {X k i : Nat} (hsize : i + k < primeCountBelow X) :
    Gilbreath.row (fun j => (Gilbreath.Problem.primesBelow X)[j]!) k i = d nthPrime k i := by
  induction k generalizing i with
  | zero =>
    change (Gilbreath.Problem.primesBelow X)[i]! = nthPrime i
    rw [sweep_primesBelow_eq]
    exact primesBelow_get (by omega)
  | succ k ih =>
    rw [Gilbreath.row_succ, d, ih (i := i) (by omega), ih (i := i + 1) (by omega)]
    rfl

/-- Translation of the original finite mathematical postcondition on the same strict endpoint. -/
theorem sweep_below_iff (X : Nat) :
    Gilbreath.Problem.GilbreathBelow X ↔ GilbreathBelow X := by
  change (∀ k, 1 ≤ k → k < Gilbreath.Problem.primeCount X →
      Gilbreath.row (fun j => (Gilbreath.Problem.primesBelow X)[j]!) k 0 = 1) ↔ _
  rw [sweep_primeCount_eq]
  constructor <;> intro hc k hk hsize
  · rw [← sweep_row_eq (X := X) (i := 0) (by omega : 0 + k < primeCountBelow X)]
    exact hc k hk hsize
  · rw [sweep_row_eq (by omega)]
    exact hc k hk hsize

theorem gilbreath_of_sweep_and_tail (X : Nat) (hfinite : Gilbreath.Problem.GilbreathBelow X)
    (htail : ∀ s, primeCountBelow X ≤ s + 2 → h s 0 ≤ 1) : GilbreathConjecture :=
  gilbreath_of_below_and_tail X ((sweep_below_iff X).mp hfinite) htail

end Conjecture

-- Generated declaration audit
#print axioms Conjecture.sweep_prime_iff
#print axioms Conjecture.sweep_primesBelow_eq
#print axioms Conjecture.sweep_primeCount_eq
#print axioms Conjecture.sweep_row_eq
#print axioms Conjecture.sweep_below_iff
#print axioms Conjecture.gilbreath_of_sweep_and_tail
