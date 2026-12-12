import Gilbreath.Triangle

namespace Gilbreath.Problem

/-- Bounded divisibility definition of ordinary primality, executable offline. -/
def Prime (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ d ∈ List.range (n+1), d ∣ n → d = 1 ∨ d = n

instance (n : Nat) : Decidable (Prime n) := by
  unfold Prime
  infer_instance

theorem prime_iff_divisors (n : Nat) :
    Prime n ↔ 2 ≤ n ∧ ∀ d, d ∣ n → d = 1 ∨ d = n := by
  constructor
  · rintro ⟨hn, hd⟩
    refine ⟨hn, ?_⟩
    intro d hdn
    have hle : d ≤ n := Nat.le_of_dvd (by omega) hdn
    exact hd d (by simp; omega) hdn
  · rintro ⟨hn, hd⟩
    exact ⟨hn, fun d _ hdn => hd d hdn⟩

theorem prime_gt_two_odd {n : Nat} (hp : Prime n) (h : 2 < n) : n % 2 = 1 := by
  have hd := (prime_iff_divisors n).mp hp
  by_cases hz : n%2 = 0
  · have he : 2 ∣ n := Nat.dvd_of_mod_eq_zero hz
    have hf := hd.2 2 he
    omega
  · omega

/-- Specification enumeration; this intentionally does not pretend to implement
    the segmented wheel sieve or to be efficient at the production bound. -/
def primesBelow (X : Nat) : List Nat :=
  (List.range X).filter (fun n => decide (Prime n))

theorem mem_primesBelow (X n : Nat) :
    n ∈ primesBelow X ↔ n < X ∧ Prime n := by
  simp [primesBelow]

def primeCount (X : Nat) : Nat := (primesBelow X).length

/-- The exact finite mathematical goal, using zero-based list entries and rows. -/
def GilbreathBelow (X : Nat) : Prop :=
  let ps := primesBelow X
  ∀ k, 1 ≤ k → k < ps.length → row (fun i => ps[i]!) k 0 = 1

theorem even_endpoint_not_prime {X : Nat} (hX : 4 ≤ X) (he : X%2 = 0) : ¬ Prime X := by
  intro hp
  have ho := prime_gt_two_odd hp (by omega)
  omega

theorem primesBelow_ordered (X : Nat) : (primesBelow X).Pairwise (· < ·) := by
  apply List.Pairwise.filter
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  simpa using hij

theorem enumerated_prime {X i : Nat} (hi : i < (primesBelow X).length) :
    Prime ((primesBelow X)[i]!) := by
  rw [getElem!_pos (primesBelow X) i hi]
  exact ((mem_primesBelow X _).mp (List.getElem_mem hi)).2

theorem enumerated_increasing {X i j : Nat}
    (hi : i < (primesBelow X).length) (hj : j < (primesBelow X).length) (hij : i < j) :
    (primesBelow X)[i]! < (primesBelow X)[j]! := by
  rw [getElem!_pos (primesBelow X) i hi, getElem!_pos (primesBelow X) j hj]
  exact (primesBelow_ordered X).rel_getElem_of_lt hi hj hij

theorem enumerated_tail_odd {X i : Nat} (hi : i+1 < (primesBelow X).length) :
    (primesBelow X)[i+1]! % 2 = 1 := by
  have h0 : 0 < (primesBelow X).length := by omega
  have hp0 := (enumerated_prime h0).1
  have hlt := enumerated_increasing h0 hi (by omega : 0 < i+1)
  exact prime_gt_two_odd (enumerated_prime hi) (by omega)

theorem primesBelow_length_ge_two {X : Nat} (hX : 4 ≤ X) :
    2 ≤ (primesBelow X).length := by
  have h2 : 2 ∈ primesBelow X := (mem_primesBelow X 2).mpr ⟨by omega, by decide⟩
  have h3 : 3 ∈ primesBelow X := (mem_primesBelow X 3).mpr ⟨by omega, by decide⟩
  cases hs : primesBelow X with
  | nil => simp [hs] at h2
  | cons a rest =>
    cases rest with
    | nil => simp [hs] at h2 h3; omega
    | cons b rest => simp

theorem even_endpoint_count {X : Nat} (hX : 4 ≤ X) (he : X%2 = 0) :
    primeCount (X+1) = primeCount X := by
  have hn := even_endpoint_not_prime hX he
  simp [primeCount, primesBelow, List.range_succ, hn]

/-- Correct finite Gilbreath statement for the specification prime enumeration.
    Binary settlement and CPU prefix truths remain explicit mathematical premises;
    this theorem does not assert that the source program establishes them. -/
theorem gilbreathBelow_of_settlement (X K : Nat) (hX : 4 ≤ X)
    (hK : 1 ≤ K) (hmax : K ≤ 4096)
    (cpu : ∀ k, 1 ≤ k → k ≤ 4096 → k < primeCount X →
      row (fun i => (primesBelow X)[i]!) k 0 = 1)
    (settled : BinaryOn
      (row (halfGap (fun i => (primesBelow X)[i]!)) (K-1)) 0
      (primeCount X - 2 - (K-1))) : GilbreathBelow X := by
  have hM := primesBelow_length_ge_two hX
  have h := finite_prime_first_column_reduction_on
    (fun i => (primesBelow X)[i]!) (K-1) (primeCount X - 2)
    (by
      intro i hi
      exact Nat.le_of_lt (enumerated_increasing (by unfold primeCount at hi; omega)
        (by unfold primeCount at hi; omega) (by omega)))
    (by
      intro i hi
      exact enumerated_tail_odd (by unfold primeCount at hi; omega))
    (by
      intro s hs hn
      exact cpu (s+1) (by omega) (by omega) (by unfold primeCount at *; omega)) settled
  intro k hk hkm
  have he : k-1+1 = k := by omega
  simpa only [he] using h (k-1) (by unfold primeCount; omega)

end Gilbreath.Problem
