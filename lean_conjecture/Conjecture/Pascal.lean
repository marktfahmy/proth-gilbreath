import Conjecture.Erosion

namespace Conjecture

/-- A row of Pascal's triangle with a running left neighbor and zero padding. -/
def pascalStep (previous : Nat) : List Nat → List Nat
  | [] => [previous]
  | x::xs => (previous+x)::pascalStep x xs

def pascalWeights : Nat → List Nat
  | 0 => [1]
  | s+1 => pascalStep 0 (pascalWeights s)

/-- Coefficient outside the stored row is zero. -/
def coefficient : List Nat → Nat → Nat
  | [], _ => 0
  | x::_, 0 => x
  | _::xs, j+1 => coefficient xs j

def binomial : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, j+1 => binomial n j + binomial n (j+1)

theorem pascalStep_length (xs : List Nat) (p : Nat) :
    (pascalStep p xs).length = xs.length+1 := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih => simp [pascalStep, ih]

theorem pascalWeights_length (s : Nat) : (pascalWeights s).length = s+1 := by
  induction s with
  | zero => rfl
  | succ s ih => simp [pascalWeights, pascalStep_length, ih]

theorem coefficient_step_zero (xs : List Nat) (p : Nat) :
    coefficient (pascalStep p xs) 0 = p+coefficient xs 0 := by
  cases xs <;> rfl

theorem coefficient_step_succ (xs : List Nat) (p j : Nat) :
    coefficient (pascalStep p xs) (j+1) = coefficient xs j + coefficient xs (j+1) := by
  induction xs generalizing p j with
  | nil => rfl
  | cons x xs ih =>
    cases j with
    | zero => exact coefficient_step_zero xs x
    | succ j => exact ih x j

theorem pascalWeights_coefficient (s j : Nat) :
    coefficient (pascalWeights s) j = binomial s j := by
  induction s generalizing j with
  | zero => cases j <;> rfl
  | succ s ih =>
    cases j with
    | zero =>
      rw [pascalWeights, coefficient_step_zero, ih, Nat.zero_add]
      cases s <;> rfl
    | succ j =>
      rw [pascalWeights, coefficient_step_succ, ih, ih]
      rfl

def weightedWindow : List Nat → (Nat → Nat) → Nat → Nat
  | [], _, _ => 0
  | x::xs, a, i => x*a i + weightedWindow xs a (i+1)

theorem weighted_pascalStep (xs : List Nat) (p : Nat) (a : Nat → Nat) (i : Nat) :
    weightedWindow (pascalStep p xs) a i =
      p*a i + weightedWindow xs a i + weightedWindow xs a (i+1) := by
  induction xs generalizing p i with
  | nil => simp [pascalStep, weightedWindow]
  | cons x xs ih =>
    simp only [pascalStep, weightedWindow, ih, Nat.add_mul]
    omega

/-- The dot product has exactly s+1 terms and coefficient j is binomial s j. -/
theorem binomial_parity (a : Nat → Nat) (s i : Nat) :
    d a s i % 2 = weightedWindow (pascalWeights s) a i % 2 := by
  induction s generalizing i with
  | zero => simp [d, pascalWeights, weightedWindow]
  | succ s ih =>
    rw [d, absDiff_bit, ih, ih, pascalWeights, weighted_pascalStep]
    simp only [Nat.zero_mul, Nat.zero_add]
    omega

end Conjecture
