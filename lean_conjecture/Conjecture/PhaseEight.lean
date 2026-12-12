import Conjecture.FiniteCheck

namespace Conjecture.PhaseRecurrence

private def checkedRow (r : Nat) : List Nat :=
  Nat.rec (primesBelow 256) (fun _ xs => finiteDiff xs) r

private theorem checkedRow_eq (r i : Nat) (inside : i < (checkedRow r).length) :
    (checkedRow r)[i]! = d nthPrime r i := by
  induction r generalizing i with
  | zero => exact primesBelow_get inside
  | succ r ih => exact finiteDiff_agrees ih i inside

set_option maxRecDepth 8192 in
private theorem checkedRow_length (r : Nat) :
    (checkedRow r).length = 54 - r := by
  induction r with
  | zero => decide +kernel
  | succ r ih =>
    change (finiteDiff (checkedRow r)).length = 54 - (r + 1)
    rw [finiteDiff_length, ih]
    omega

private def checkedBit (s : Nat) : Nat :=
  ((checkedRow (s + 1))[1]! / 2) % 2

private theorem checkedBit_eq (s : Nat) (hs : s ≤ 38) :
    checkedBit s = h s 0 % 2 := by
  unfold checkedBit
  rw [checkedRow_eq (s + 1) 1 (by rw [checkedRow_length]; omega)]
  rw [prime_tail_half s 0]
  omega

/-- For each residue, its first half-depth is compared to this later phase. -/
private def witness (a : Fin 8) : Nat :=
  ([1, 2, 1, 1, 1, 1, 4, 3] : List Nat)[a.val]!

set_option maxRecDepth 8192 in
private theorem checkedWitnesses :
    ∀ a : Fin 8, a.val + 8 * witness a ≤ 38 ∧
      checkedBit a.val ≠ checkedBit (a.val + 8 * witness a) := by
  decide +kernel

/-- Each of the eight temporal residue classes contains both parity values
among the half-depths through 38 of the canonical prime triangle. -/
theorem eight_phase_witnesses (a : Nat) (ha : a < 8) :
    ∃ k l, h (a + 8 * k) 0 % 2 ≠ h (a + 8 * l) 0 % 2 := by
  let u : Fin 8 := ⟨a, ha⟩
  obtain ⟨small, neq⟩ := checkedWitnesses u
  refine ⟨0, witness u, ?_⟩
  change checkedBit a ≠ checkedBit (a + 8 * witness u) at neq
  rw [checkedBit_eq a (by omega), checkedBit_eq (a + 8 * witness u) small] at neq
  simpa using neq

end Conjecture.PhaseRecurrence
