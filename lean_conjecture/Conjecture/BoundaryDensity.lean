import Conjecture.RootLyapunov

namespace Conjecture.BoundaryDensity

open RootLyapunov

def failure (s : Nat) : Nat := if d nthPrime (s+1) 0 = 1 then 0 else 1
def excess (s : Nat) : Nat := h s 0 - 1
def quiet (L s : Nat) : Nat := if sumOddBit s L = 0 then 1 else 0

private def active (s : Nat) : Nat :=
  if rootExcess s = 0 ∨ h s 0 = 0 then 0 else 1

private theorem balance (s : Nat) :
    rootExcess (s+1) + active s ≤ rootExcess s + excess s := by
  rw [rootExcess_step]
  unfold active excess
  split <;> omega

private theorem telescope (A N : Nat) :
    rootExcess (A+N) + sumRange active A N ≤ rootExcess A + sumRange excess A N := by
  induction N with
  | zero => simp [sumRange]
  | succ N ih =>
    have := balance (A+N)
    simp only [sumRange, ← Nat.add_assoc]
    omega

private theorem cover (s L : Nat) :
    failure s ≤ quiet L s + sumRange active s L := by
  unfold failure quiet
  by_cases hz : d nthPrime (s+1) 0 = 1
  · simp [hz]
  have hp : rootExcess s ≠ 0 := fun h => hz ((rootExcess_eq_zero_iff s).mp h)
  have small : sumRange active s L = 0 →
      rootExcess (s+L) = rootExcess s ∧ sumOddBit s L = 0 := by
    induction L with
    | zero => simp [sumOddBit, sumRange]
    | succ L ih =>
      rw [sumRange]
      intro he
      obtain ⟨hs,hb⟩ := ih (by omega)
      have ha : active (s+L) = 0 := by omega
      unfold active at ha
      have hh : h (s+L) 0 = 0 := by split at ha <;> omega
      unfold sumOddBit at hb ⊢
      rw [Nat.add_succ, rootExcess_step, hh, hs, sumRange, hb, hh]
      simp
  split <;> split <;> omega

private theorem join (f : Nat → Nat) (A n k : Nat) :
    sumRange f A (n+k) = sumRange f A n + sumRange f (A+n) k := by
  induction k with
  | zero => simp [sumRange]
  | succ k ih =>
    rw [Nat.add_succ, sumRange, ih]; conv => rhs; rhs; rw [sumRange]
    rw [Nat.add_assoc A, Nat.add_assoc]

private theorem windows (f : Nat → Nat) (A N L : Nat) :
    sumRange (fun s => sumRange f s L) A N ≤ L * sumRange f A (N+L) := by
  induction L with
  | zero =>
    have h : ∀ n, sumRange (fun _ => 0) A n = 0 := by
      intro n
      induction n <;> simp_all [sumRange]
    simp [sumRange,h]
  | succ L ih =>
    have hshift : sumRange (fun s => f (s+L)) A N = sumRange f (A+L) N := by
      clear ih
      induction N with
      | zero => rfl
      | succ N hn =>
        rw [sumRange, show A+N+L=A+L+N by omega]; conv => rhs; rw [sumRange]
        rw [hn]
    have hl : sumRange f (A+L) N ≤ sumRange f A (N+L) := by
      rw [Nat.add_comm N, join]
      omega
    simp only [sumRange, sumRange_add, hshift]
    rw [Nat.succ_mul]
    exact Nat.add_le_add (Nat.le_trans ih (Nat.mul_le_mul_left _ (Nat.le_add_right ..)))
      (Nat.le_trans hl (Nat.le_add_right ..))

/-- Finite full-root failure bound. The final reserve is retained, so
the bound also applies to intervals that start or end during an excursion. -/
theorem failure_count (A N L : Nat) :
    sumRange failure A N + L * rootExcess (A+(N+L)) ≤
    sumRange (quiet L) A N + L * (rootExcess A + sumRange excess A (N+L)) := by
  have h := sumRange_mono failure (fun s => quiet L s + sumRange active s L) A N
    (fun j _ => cover (A+j) L)
  rw [sumRange_add] at h
  have hw := windows active A N L
  have hb := Nat.mul_le_mul_left L (telescope A (N+L))
  rw [Nat.mul_add L (rootExcess _)] at hb
  omega


/-- Integer formulation of convergence of the nonnegative average to zero. -/
def ZeroMean (f : Nat → Nat) : Prop :=
  ∀ B : Nat, ∃ K, ∀ n, K ≤ n → B * sumRange f 0 n ≤ n

/-- Density transfer using only average half-root excess and the frequency
of fixed-length windows with no odd bit. No bound on the maximum drought
or pointwise bound on the half-root is required. -/
theorem density_transfer (hz : ZeroMean excess)
    (hd : ∀ B : Nat, ∃ L K, ∀ n, K ≤ n → B * sumRange (quiet L) 0 n ≤ n) :
    ZeroMean failure := by
  intro B
  obtain ⟨L,J,hJ⟩ := hd (4*B)
  obtain ⟨K,hK⟩ := hz (4*B*L)
  refine ⟨J+K+L, ?_⟩
  intro n hn
  have h1 := hJ n (by omega)
  have h2 := hK (n+L) (by omega)
  have h0 : rootExcess 0 = 0 := (rootExcess_eq_zero_iff 0).mpr prime_left_one
  have ha := failure_count 0 n L
  simp only [h0, Nat.zero_add] at ha
  have hb := Nat.mul_le_mul_left (4*B) (Nat.le_trans (Nat.le_add_right ..) ha)
  rw [Nat.mul_add, ← Nat.mul_assoc (4*B) L, Nat.mul_assoc 4 B] at hb
  omega

end Conjecture.BoundaryDensity
