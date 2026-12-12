import Std

namespace Gilbreath

def absDiff (a b : Nat) : Nat := (a - b) + (b - a)

def row (a : Nat → Nat) : Nat → Nat → Nat
  | 0, i => a i
  | s + 1, i => absDiff (row a s i) (row a s (i + 1))

def BinaryOn (a : Nat → Nat) (lo len : Nat) : Prop :=
  ∀ i, lo ≤ i → i < lo + len → a i ≤ 1

@[simp] theorem row_zero (a : Nat → Nat) (i : Nat) : row a 0 i = a i := rfl
@[simp] theorem row_succ (a : Nat → Nat) (s i : Nat) :
    row a (s+1) i = absDiff (row a s i) (row a s (i+1)) := rfl

theorem absDiff_binary {a b : Nat} (ha : a ≤ 1) (hb : b ≤ 1) : absDiff a b ≤ 1 := by
  unfold absDiff
  omega

theorem absDiff_mul (c a b : Nat) : absDiff (c*a) (c*b) = c * absDiff a b := by
  unfold absDiff
  rw [← Nat.mul_sub_left_distrib, ← Nat.mul_sub_left_distrib, Nat.mul_add]

theorem row_locality (a b : Nat → Nat) (s i : Nat)
    (h : ∀ j, i ≤ j → j ≤ i+s → a j = b j) : row a s i = row b s i := by
  induction s generalizing i with
  | zero => exact h i (by omega) (by omega)
  | succ s ih =>
    simp only [row_succ]
    rw [ih i (by intro j hj hk; exact h j hj (by omega)),
        ih (i+1) (by intro j hj hk; exact h j (by omega) (by omega))]

theorem row_shift (a : Nat → Nat) (offset s i : Nat) :
    row (fun j => a (offset+j)) s i = row a s (offset+i) := by
  induction s generalizing i with
  | zero => rfl
  | succ s ih => simp only [row_succ, ih]; congr 1 <;> congr 1 <;> omega

theorem row_mul (a : Nat → Nat) (c s i : Nat) :
    row (fun j => c*a j) s i = c * row a s i := by
  induction s generalizing i with
  | zero => rfl
  | succ s ih => simp only [row_succ, ih, absDiff_mul]

theorem row_add (a : Nat → Nat) (s t i : Nat) :
    row a (s+t) i = row (row a s) t i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih => simp only [Nat.add_succ, row_succ, ih]

theorem binary_propagation (a : Nat → Nat) (lo len s : Nat)
    (h : BinaryOn a lo len) : BinaryOn (row a s) lo (len-s) := by
  induction s with
  | zero => exact h
  | succ s ih =>
    intro i hi hj
    apply absDiff_binary
    · exact ih i hi (by omega)
    · exact ih (i+1) (by omega) (by omega)

theorem row_scaled_tail (a h : Nat → Nat) (s i : Nat)
    (ht : ∀ j, a (j+1) = 2*h j) : row a s (i+1) = 2 * row h s i := by
  have he : row (fun j => a (1+j)) s i = row (fun j => 2*h j) s i := by
    apply row_locality
    intro j _ _
    simpa [Nat.add_comm] using ht j
  rw [row_shift, row_mul] at he
  simpa [Nat.add_comm] using he

theorem absDiff_one_twice_binary {b : Nat} (hb : b ≤ 1) : absDiff 1 (2*b) = 1 := by
  unfold absDiff
  omega

/-- Mathematical finite reduction: a is the first difference row, h its half-gap tail.
    All domains are explicit; prefixCheck checks and settlement are independent premises. -/
theorem finite_first_column_reduction (a h : Nat → Nat) (K N : Nat)
    (ht : ∀ j, a (j+1) = 2*h j)
    (prefixCheck : ∀ s, s ≤ K → s ≤ N → row a s 0 = 1)
    (settled : BinaryOn (row h K) 0 (N-K)) :
    ∀ s, s ≤ N → row a s 0 = 1 := by
  intro s hs
  induction s with
  | zero => exact prefixCheck 0 (by omega) hs
  | succ s ih =>
    by_cases hk : s+1 ≤ K
    · exact prefixCheck (s+1) hk hs
    · have hks : K ≤ s := by omega
      have hb : row h s 0 ≤ 1 := by
        have hp := binary_propagation (row h K) 0 (N-K) (s-K) settled
        have hh := hp 0 (by omega) (by omega)
        rw [← row_add] at hh
        simpa [Nat.add_sub_of_le hks] using hh
      rw [row_succ, ih (by omega), row_scaled_tail a h s 0 ht]
      exact absDiff_one_twice_binary hb

/-- Zero-based p gives the request's one-based h₁(i)=(p_(i+3)-p_(i+2))/2. -/
def halfGap (p : Nat → Nat) (i : Nat) : Nat := (p (i+2) - p (i+1))/2

theorem odd_gap_twice_half (x y : Nat) (hxy : x ≤ y)
    (hx : x % 2 = 1) (hy : y % 2 = 1) :
    absDiff x y = 2*((y-x)/2) := by
  unfold absDiff
  omega

/-- Oddness and ordering are sufficient; primality belongs to sieve refinement. -/
theorem prime_half_gap_reduction (p : Nat → Nat)
    (ordered : ∀ i, p (i+1) ≤ p (i+2))
    (odd : ∀ i, p (i+1) % 2 = 1) (s i : Nat) :
    row p (s+1) (i+1) = 2 * row (halfGap p) s i := by
  have ht : ∀ j, row p 1 (j+1) = 2 * halfGap p j := by
    intro j
    exact odd_gap_twice_half _ _ (ordered j) (odd j) (by simpa [Nat.add_assoc] using odd (j+1))
  have hh := row_scaled_tail (row p 1) (halfGap p) s i ht
  rw [← row_add] at hh
  simpa [Nat.add_comm] using hh

theorem finite_prime_first_column_reduction (p : Nat → Nat) (K N : Nat)
    (ordered : ∀ i, p (i+1) ≤ p (i+2))
    (odd : ∀ i, p (i+1) % 2 = 1)
    (prefixCheck : ∀ s, s ≤ K → s ≤ N → row p (s+1) 0 = 1)
    (settled : BinaryOn (row (halfGap p) K) 0 (N-K)) :
    ∀ s, s ≤ N → row p (s+1) 0 = 1 := by
  have ht : ∀ j, row p 1 (j+1) = 2 * halfGap p j := by
    intro j
    simpa using prime_half_gap_reduction p ordered odd 0 j
  have hh := finite_first_column_reduction (row p 1) (halfGap p) K N ht
    (by intro s hs hn; simpa [← row_add, Nat.add_comm] using prefixCheck s hs hn) settled
  intro s hs
  simpa [← row_add, Nat.add_comm] using hh s hs

/-- Finite-domain variant: no values outside the required input cone are assumed. -/
theorem row_scaled_tail_finite (a h : Nat → Nat) (extent s i : Nat)
    (ht : ∀ j, j < extent → a (j+1) = 2*h j)
    (bound : i+s < extent) : row a s (i+1) = 2 * row h s i := by
  induction s generalizing i with
  | zero => exact ht i (by omega)
  | succ s ih =>
    rw [row_succ, ih i (by omega),
      show i+1+1 = (i+1)+1 from rfl, ih (i+1) (by omega), absDiff_mul]
    rfl

theorem finite_first_column_reduction_on (a h : Nat → Nat) (K N : Nat)
    (ht : ∀ j, j < N → a (j+1) = 2*h j)
    (prefixCheck : ∀ s, s ≤ K → s ≤ N → row a s 0 = 1)
    (settled : BinaryOn (row h K) 0 (N-K)) :
    ∀ s, s ≤ N → row a s 0 = 1 := by
  intro s hs
  induction s with
  | zero => exact prefixCheck 0 (by omega) hs
  | succ s ih =>
    by_cases hk : s+1 ≤ K
    · exact prefixCheck (s+1) hk hs
    · have hks : K ≤ s := by omega
      have hb : row h s 0 ≤ 1 := by
        have hp := binary_propagation (row h K) 0 (N-K) (s-K) settled
        have hh := hp 0 (by omega) (by omega)
        rw [← row_add] at hh
        simpa [Nat.add_sub_of_le hks] using hh
      rw [row_succ, ih (by omega), row_scaled_tail_finite a h N s 0 ht (by omega)]
      exact absDiff_one_twice_binary hb

/-- Finite prime-array reduction through difference order N+1, using only
    odd prime entries p(1)..p(N+1). -/
theorem finite_prime_first_column_reduction_on (p : Nat → Nat) (K N : Nat)
    (ordered : ∀ i, i < N → p (i+1) ≤ p (i+2))
    (odd : ∀ i, i ≤ N → p (i+1) % 2 = 1)
    (prefixCheck : ∀ s, s ≤ K → s ≤ N → row p (s+1) 0 = 1)
    (settled : BinaryOn (row (halfGap p) K) 0 (N-K)) :
    ∀ s, s ≤ N → row p (s+1) 0 = 1 := by
  have ht : ∀ j, j < N → row p 1 (j+1) = 2 * halfGap p j := by
    intro j hj
    exact odd_gap_twice_half _ _ (ordered j hj) (odd j (by omega))
      (by simpa [Nat.add_assoc] using odd (j+1) (by omega))
  have hh := finite_first_column_reduction_on (row p 1) (halfGap p) K N ht
    (by intro s hs hn; simpa [← row_add, Nat.add_comm] using prefixCheck s hs hn) settled
  intro s hs
  simpa [← row_add, Nat.add_comm] using hh s hs

end Gilbreath
