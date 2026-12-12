import Conjecture.Bridge

namespace Conjecture

def finiteDiff (xs : List Nat) : List Nat := List.zipWith absDiff xs xs.tail

theorem finiteDiff_length (xs : List Nat) : (finiteDiff xs).length = xs.length - 1 := by
  simp [finiteDiff, Nat.min_eq_right (Nat.sub_le _ _)]

theorem finiteDiff_get {xs : List Nat} {i : Nat} (hi : i < (finiteDiff xs).length) :
    (finiteDiff xs)[i]! = absDiff xs[i]! xs[i + 1]! := by
  have hlen := finiteDiff_length xs
  have hi0 : i < xs.length := by omega
  have hi1 : i + 1 < xs.length := by omega
  rw [getElem!_pos (finiteDiff xs) i hi, getElem!_pos xs i hi0, getElem!_pos xs (i + 1) hi1]
  simp [finiteDiff, List.getElem_zipWith]

theorem finiteDiff_agrees {xs : List Nat} {a : Nat → Nat} {r : Nat}
    (hr : ∀ i, i < xs.length → xs[i]! = d a r i) :
    ∀ i, i < (finiteDiff xs).length → (finiteDiff xs)[i]! = d a (r + 1) i := by
  intro i hi
  have := finiteDiff_length xs
  rw [finiteDiff_get hi, hr i (by omega), hr (i + 1) (by omega)]
  rfl

/-- Checks the heads of consecutive difference rows, starting with the supplied row. -/
def checkHeads : Nat → List Nat → Bool
  | 0, _ => true
  | _ + 1, [] => true
  | t + 1, x :: xs => decide (x = 1) && checkHeads t (finiteDiff (x :: xs))

theorem checkHeads_iff (t : Nat) {a : Nat → Nat} {xs : List Nat} {r : Nat}
    (ht : t ≤ xs.length) (hr : ∀ i, i < xs.length → xs[i]! = d a r i) :
    checkHeads t xs = true ↔ ∀ k, k < t → d a (r + k) 0 = 1 := by
  induction t generalizing xs r with
  | zero => simp [checkHeads]
  | succ t ih =>
    cases xs with
    | nil => simp at ht
    | cons x xs =>
      have hlen := finiteDiff_length (x :: xs)
      have hnext := ih (xs := finiteDiff (x :: xs)) (r := r + 1)
        (by omega) (finiteDiff_agrees hr)
      have hx : x = d a r 0 := by simpa using hr 0 (by simp)
      simp only [checkHeads, Bool.and_eq_true, decide_eq_true_eq]
      rw [hnext, hx]
      constructor
      · rintro ⟨h0, hs⟩ k hk
        cases k with
        | zero => exact h0
        | succ k => simpa [Nat.add_assoc, Nat.add_comm 1 k] using hs k (by omega)
      · intro H
        refine ⟨H 0 (by omega), fun k hk => ?_⟩
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using H (k + 1) (by omega)

def checkBelow (X : Nat) : Bool :=
  let ps := primesBelow X
  checkHeads (ps.length - 1) (finiteDiff ps)

theorem checkBelow_iff (X : Nat) : checkBelow X = true ↔ GilbreathBelow X := by
  have hr : ∀ i, i < (primesBelow X).length → (primesBelow X)[i]! = d nthPrime 0 i :=
    fun _ hi => primesBelow_get hi
  have hc := checkHeads_iff ((primesBelow X).length - 1) (Nat.le_of_eq (finiteDiff_length _).symm)
    (finiteDiff_agrees hr)
  change checkHeads _ _ = true ↔ ∀ k, 1 ≤ k → k < (primesBelow X).length → _
  rw [hc]
  constructor
  · intro H k hk hsize
    cases k with
    | zero => omega
    | succ k => simpa [Nat.add_comm 1 k] using H k (by omega)
  · intro H k hk
    exact H (1 + k) (by omega) (by omega)

set_option maxRecDepth 8192 in
theorem gilbreathBelow_256 : GilbreathBelow 256 :=
  (checkBelow_iff 256).mp (by decide +kernel)

end Conjecture
