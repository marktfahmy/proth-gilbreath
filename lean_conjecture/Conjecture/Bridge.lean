import Conjecture.Defs

namespace Conjecture

/-- Strict upper endpoint, matching the finite sweep's mathematical specification. -/
def primesBelow (X : Nat) : List Nat :=
  (List.range X).filter (fun p => decide (IsPrime p))

def primeCountBelow (X : Nat) : Nat := (primesBelow X).length

def GilbreathBelow (X : Nat) : Prop :=
  ∀ k, 1 ≤ k → k < primeCountBelow X → d nthPrime k 0 = 1

theorem primesBelow_succ (X : Nat) :
    primesBelow (X + 1) = primesBelow X ++ (if IsPrime X then [X] else []) := by
  by_cases hp : IsPrime X <;> simp [primesBelow, List.range_succ, hp]

/-- Enumerating by trial division and taking the initial segment of nthPrime coincide. -/
theorem primesBelow_enumeration (X : Nat) :
    primesBelow X = (List.range (primeCountBelow X)).map nthPrime ∧
      ∀ i, i < primeCountBelow X ↔ nthPrime i < X := by
  induction X with
  | zero => simp [primeCountBelow, primesBelow]
  | succ X ih =>
    obtain ⟨hlist, hcut⟩ := ih
    by_cases hp : IsPrime X
    · obtain ⟨j, hj⟩ := nthPrime_surjective hp
      have heq : j = primeCountBelow X := by
        by_cases hlt : j < primeCountBelow X
        · have := (hcut j).mp hlt; omega
        · by_cases hgt : primeCountBelow X < j
          · have hnext := nthPrime_strict hgt
            have := (hcut (primeCountBelow X)).mpr (by omega)
            omega
          · omega
      have hlast : nthPrime (primeCountBelow X) = X := heq ▸ hj
      have hl : primesBelow (X + 1) = primesBelow X ++ [X] := by
        simp [primesBelow_succ, hp]
      have hs : primeCountBelow (X + 1) = primeCountBelow X + 1 := by
        simp [primeCountBelow, hl]
      rw [hs]
      refine ⟨?_, ?_⟩
      · rw [hl, List.range_succ, List.map_append, ← hlist]
        simp [hlast]
      · intro i
        constructor
        · intro hi
          by_cases he : i = primeCountBelow X
          · rw [he, hlast]; omega
          · have := (hcut i).mp (by omega); omega
        · intro hi
          by_cases hi' : nthPrime i < X
          · have := (hcut i).mpr hi'; omega
          · by_cases hgt : primeCountBelow X < i
            · have := nthPrime_strict hgt; omega
            · omega
    · have hl : primesBelow (X + 1) = primesBelow X := by
        simp [primesBelow_succ, hp]
      have hs : primeCountBelow (X + 1) = primeCountBelow X := by
        rw [primeCountBelow, hl]; rfl
      rw [hs, hl]
      refine ⟨hlist, fun i => ?_⟩
      have hne : nthPrime i ≠ X := fun he => hp (he ▸ nthPrime_prime i)
      rw [hcut]
      omega

theorem nthPrime_lt_cutoff_iff (X i : Nat) :
    nthPrime i < X ↔ i < primeCountBelow X :=
  ((primesBelow_enumeration X).2 i).symm

theorem primesBelow_get {X i : Nat} (hi : i < primeCountBelow X) :
    (primesBelow X)[i]! = nthPrime i := by
  rw [(primesBelow_enumeration X).1]
  have hb : i < ((List.range (primeCountBelow X)).map nthPrime).length := by simpa
  rw [getElem!_pos _ i hb]
  simp

theorem primeCountBelow_succ_of_nonprime {X : Nat} (hp : ¬ IsPrime X) :
    primeCountBelow (X + 1) = primeCountBelow X := by
  simp [primeCountBelow, primesBelow_succ, hp]

theorem primeCountBelow_even_endpoint {X : Nat} (hX : 4 ≤ X) (he : X % 2 = 0) :
    primeCountBelow (X + 1) = primeCountBelow X := by
  apply primeCountBelow_succ_of_nonprime
  intro hp
  have := hp.2 2 (Nat.dvd_of_mod_eq_zero he)
  omega

theorem gilbreathBelow_iff_boundary (X : Nat) :
    GilbreathBelow X ↔ ∀ s, s + 2 < primeCountBelow X → h s 0 ≤ 1 :=
  left_prefix_iff_boundary (primeCountBelow X)

theorem gilbreath_iff_below_and_tail (X : Nat) :
    GilbreathConjecture ↔
      GilbreathBelow X ∧ (∀ s, primeCountBelow X ≤ s + 2 → h s 0 ≤ 1) := by
  constructor
  · intro hg
    exact ⟨fun k hk _ => hg k hk, fun s _ => gilbreath_iff_boundary.mp hg s⟩
  · rintro ⟨hfinite, htail⟩
    apply gilbreath_iff_boundary.mpr
    intro s
    by_cases hs : s + 2 < primeCountBelow X
    · exact (gilbreathBelow_iff_boundary X).mp hfinite s hs
    · exact htail s (by omega)

theorem gilbreath_of_below_and_tail (X : Nat) (hfinite : GilbreathBelow X)
    (htail : ∀ s, primeCountBelow X ≤ s + 2 → h s 0 ≤ 1) : GilbreathConjecture :=
  (gilbreath_iff_below_and_tail X).mpr ⟨hfinite, htail⟩

end Conjecture
