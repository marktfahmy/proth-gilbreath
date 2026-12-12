import Conjecture.SublinearCap
import Conjecture.LinearStepdown
import Conjecture.SingleAncestor
import Gilbreath.Problem

namespace Conjecture.SublinearCap

private theorem sweep_prime_iff (n : Nat) : Gilbreath.Problem.Prime n ↔ IsPrime n :=
  Gilbreath.Problem.prime_iff_divisors n

private theorem sweep_primesBelow_eq (X : Nat) :
    Gilbreath.Problem.primesBelow X = primesBelow X := by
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

private theorem sweep_row_eq {X k i : Nat} (hsize : i + k < primeCountBelow X) :
    Gilbreath.row (fun j => (Gilbreath.Problem.primesBelow X)[j]!) k i = d nthPrime k i := by
  induction k generalizing i with
  | zero =>
    change (Gilbreath.Problem.primesBelow X)[i]! = nthPrime i
    rw [sweep_primesBelow_eq]
    exact primesBelow_get (by omega)
  | succ k ih =>
    rw [Gilbreath.row_succ, d, ih (i := i) (by omega), ih (i := i + 1) (by omega)]
    rfl

/-- Equivalence between the finite sweep postcondition and `Conjecture.GilbreathBelow`. -/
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

/-- Bridge from a verified finite sweep `Gilbreath.Problem.GilbreathBelow X` together
with Observation R and `NoShortPeriods` to the full `GilbreathConjecture`. -/
theorem gilbreath_of_sweep_and_observation_R (X : Nat) (B : Nat → Nat) (N0 S0 : Nat)
    (r : Nat → Nat) (hfinite : Gilbreath.Problem.GilbreathBelow X)
    (hcov : S0 + 2 ≤ primeCountBelow X) (hNP : NoShortPeriods B N0)
    (hR : ∀ s, S0 ≤ s → N0 ≤ s + 2 ∧ r s ≤ s ∧ 2 * r s + 1 ≤ B (s + 2) ∧
      ∀ i, i ≤ s - r s → h (r s) i ≤ 2) :
    GilbreathConjecture :=
  observation_R_gilbreath X B N0 S0 r ((sweep_below_iff X).mp hfinite) hcov hNP hR

/-- Rational-power bridge from a verified finite sweep and `NoShortPowerPeriods` to the
full `GilbreathConjecture`. -/
theorem gilbreath_of_sweep_and_observation_R_power (X p q N0 S0 : Nat) (r : Nat → Nat)
    (hfinite : Gilbreath.Problem.GilbreathBelow X)
    (hcov : S0 + 2 ≤ primeCountBelow X) (hNP : NoShortPowerPeriods p q N0)
    (hR : ∀ s, S0 ≤ s → N0 ≤ s + 2 ∧ r s ≤ s ∧ (2 * r s + 1) ^ q ≤ (s + 2) ^ p ∧
      ∀ i, i ≤ s - r s → h (r s) i ≤ 2) :
    GilbreathConjecture :=
  observation_R_power_gilbreath X p q N0 S0 r ((sweep_below_iff X).mp hfinite) hcov hNP hR

/-- Window-settlement bridge from a verified finite sweep and `NoShortPeriods`. -/
theorem gilbreath_of_sweep_and_windowCapTwo (X : Nat) (B : Nat → Nat) (N0 S0 : Nat)
    (r : Nat → Nat) (hfinite : Gilbreath.Problem.GilbreathBelow X)
    (hcov : S0 + 2 ≤ primeCountBelow X) (hNP : NoShortPeriods B N0)
    (hwin : WindowCapTwo r S0)
    (hN0 : ∀ s, S0 ≤ s → N0 ≤ s + 2)
    (hB : ∀ s, S0 ≤ s → 2 * r s + 1 ≤ B (s + 2)) :
    GilbreathConjecture :=
  observation_R_gilbreath_of_windowCapTwo X B N0 S0 r ((sweep_below_iff X).mp hfinite)
    hcov hNP hwin hN0 hB

/-- Rational-power window-settlement bridge from a verified finite sweep. -/
theorem gilbreath_of_sweep_and_windowCapTwo_power (X p q N0 S0 : Nat) (r : Nat → Nat)
    (hfinite : Gilbreath.Problem.GilbreathBelow X)
    (hcov : S0 + 2 ≤ primeCountBelow X) (hNP : NoShortPowerPeriods p q N0)
    (hwin : WindowCapTwo r S0)
    (hN0 : ∀ s, S0 ≤ s → N0 ≤ s + 2)
    (hpow : ∀ s, S0 ≤ s → (2 * r s + 1) ^ q ≤ (s + 2) ^ p) :
    GilbreathConjecture :=
  observation_R_power_gilbreath_of_windowCapTwo X p q N0 S0 r ((sweep_below_iff X).mp hfinite)
    hcov hNP hwin hN0 hpow

/-- Bridge from a verified finite sweep, `HStarStepdown`, and `NoShortPeriods` to the full
`GilbreathConjecture`. -/
theorem gilbreath_of_sweep_and_HStarStepdown (X : Nat) (B H L : Nat → Nat) (N0 S0 : Nat)
    (hfinite : Gilbreath.Problem.GilbreathBelow X)
    (hcov : S0 + 2 ≤ primeCountBelow X) (hNP : NoShortPeriods B N0)
    (hH : LinearStepdown.HStarStepdown H L S0)
    (hN0 : ∀ s, S0 ≤ s → N0 ≤ s + 2)
    (hB : ∀ s, S0 ≤ s → 2 * ((H s - 2) * L s) + 1 ≤ B (s + 2)) :
    GilbreathConjecture :=
  LinearStepdown.gilbreath_of_HStarStepdown X B H L N0 S0 ((sweep_below_iff X).mp hfinite)
    hcov hNP hH hN0 hB

/-- Rational-power bridge from a verified finite sweep, `HStarStepdown`, and
`NoShortPowerPeriods p q N0` to the full `GilbreathConjecture`. -/
theorem gilbreath_of_sweep_and_HStarStepdown_power (X p q N0 S0 : Nat) (H L : Nat → Nat)
    (hfinite : Gilbreath.Problem.GilbreathBelow X)
    (hcov : S0 + 2 ≤ primeCountBelow X) (hNP : NoShortPowerPeriods p q N0)
    (hH : LinearStepdown.HStarStepdown H L S0)
    (hN0 : ∀ s, S0 ≤ s → N0 ≤ s + 2)
    (hpow : ∀ s, S0 ≤ s → (2 * ((H s - 2) * L s) + 1) ^ q ≤ (s + 2) ^ p) :
    GilbreathConjecture :=
  LinearStepdown.gilbreath_of_HStarStepdown_power X p q N0 S0 H L
    ((sweep_below_iff X).mp hfinite) hcov hNP hH hN0 hpow

/-- Single-Ancestor bridge from a verified finite sweep, `SingleAncestorCapTwo`, and
`NoShortPeriods` to the full `GilbreathConjecture`. -/
theorem gilbreath_of_sweep_and_singleAncestor (X : Nat) (B : Nat → Nat) (N0 S0 : Nat)
    (r : Nat → Nat) (hfinite : Gilbreath.Problem.GilbreathBelow X)
    (hcov : S0 + 2 ≤ primeCountBelow X) (hNP : NoShortPeriods B N0)
    (hanc : SingleAncestor.SingleAncestorCapTwo r S0)
    (hN0 : ∀ s, S0 ≤ s → N0 ≤ s + 2)
    (hB : ∀ s, S0 ≤ s → 2 * r s + 1 ≤ B (s + 2)) :
    GilbreathConjecture :=
  SingleAncestor.singleAncestor_observation_R_gilbreath X B N0 S0 r
    ((sweep_below_iff X).mp hfinite) hcov hNP hanc hN0 hB

/-- Rational-power Single-Ancestor bridge from a verified finite sweep to the full
`GilbreathConjecture`. -/
theorem gilbreath_of_sweep_and_singleAncestor_power (X p q N0 S0 : Nat) (r : Nat → Nat)
    (hfinite : Gilbreath.Problem.GilbreathBelow X)
    (hcov : S0 + 2 ≤ primeCountBelow X) (hNP : NoShortPowerPeriods p q N0)
    (hanc : SingleAncestor.SingleAncestorCapTwo r S0)
    (hN0 : ∀ s, S0 ≤ s → N0 ≤ s + 2)
    (hpow : ∀ s, S0 ≤ s → (2 * r s + 1) ^ q ≤ (s + 2) ^ p) :
    GilbreathConjecture :=
  SingleAncestor.singleAncestor_observation_R_power_gilbreath X p q N0 S0 r
    ((sweep_below_iff X).mp hfinite) hcov hNP hanc hN0 hpow

end Conjecture.SublinearCap

-- Declaration dependency audit
#print axioms Conjecture.SublinearCap.sweep_primeCount_eq
#print axioms Conjecture.SublinearCap.sweep_below_iff
#print axioms Conjecture.SublinearCap.gilbreath_of_sweep_and_observation_R
#print axioms Conjecture.SublinearCap.gilbreath_of_sweep_and_observation_R_power
#print axioms Conjecture.SublinearCap.gilbreath_of_sweep_and_windowCapTwo
#print axioms Conjecture.SublinearCap.gilbreath_of_sweep_and_windowCapTwo_power
#print axioms Conjecture.SublinearCap.gilbreath_of_sweep_and_HStarStepdown
#print axioms Conjecture.SublinearCap.gilbreath_of_sweep_and_HStarStepdown_power
#print axioms Conjecture.SublinearCap.gilbreath_of_sweep_and_singleAncestor
#print axioms Conjecture.SublinearCap.gilbreath_of_sweep_and_singleAncestor_power
