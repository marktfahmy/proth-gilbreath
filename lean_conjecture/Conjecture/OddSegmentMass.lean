import Conjecture.RankObstructions

namespace Conjecture.OddSegmentMass

open RootLyapunov RecordLoss GreedyFootprint MeshContent RankObstructions

private theorem down (a : Nat → Nat) (s r t : Nat) (le : r ≤ t) (fit : t ≤ s) :
    value a s t ≤ value a s r := by
  have z := (leaf_bounds (d a r) (t-r) (pathColumn a s t)).2.2
  rw [← d_restart, show r+(t-r)=t by omega, ← path_restart a s r t le fit] at z
  exact z

private theorem factor (q : Nat) (f : Nat → Nat) (i n : Nat) :
    q * sumRange f i n = sumRange (fun j => q*f j) i n := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => simp only [sumRange, Nat.mul_add, ih]

/-- A group with nonzero odd mass. Its right endpoint fixes the spatial base.
A successful group is charged at the actual height, even if some sites exceed it. -/
def Paid (a : Nat → Nat) (s r k : Nat) : Prop :=
  let j := pathColumn a s (r+k)
  let q := value a s r
  (∀ t, r ≤ t → t ≤ r+k → value a s t = q) ∧
  q%2 = 1 ∧ (∀ x, j ≤ x → x ≤ j+k → q ∣ d a r x) ∧
  q * ones a r j (k+1) ≤ sumRange (d a r) j (k+1)

theorem paid_of_equal (a : Nat → Nat) (s r k : Nat) (fit : r+k ≤ s)
    (positive : 0 < ones a r (pathColumn a s (r+k)) (k+1))
    (eq : value a s (r+k) = value a s r) : Paid a s r k := by
  let j := pathColumn a s (r+k)
  let q := value a s r
  have hit : d a (r+k) j = q := eq
  have restart : pathColumn a s r = leaf (d a r) k j := by
    have h := path_restart a s r (r+k) (by omega) fit
    rw [show r+k-r=k by omega] at h
    exact h
  have f : d a r (leaf (d a r) k j) = d (d a r) k j := by
    rw [← restart, ← d_restart, hit]
    rfl
  have div := lossless_divides (d a r) k j f
  rw [← d_restart,hit] at div
  refine ⟨?_,?_,div,?_⟩
  · intro t l u
    exact Nat.le_antisymm (down a s _ _ l (by omega))
      (eq ▸ down a s t (r+k) u fit)
  · change q % 2 = 1
    apply Classical.byContradiction
    intro ne
    have even : 2 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
    have zero (n : Nat) (bound : n ≤ k+1) : ones a r j n = 0 := by
      unfold ones
      induction n with
      | zero => rfl
      | succ n ih =>
        have p := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans even
          (div (j+n) (by omega) (by omega)))
        rw [sumRange, ih (by omega), p]
    exact Nat.ne_of_gt positive (zero _ (by omega))
  · change q * ones a r j (k+1) ≤ sumRange (d a r) j (k+1)
    unfold ones
    rw [factor]
    apply sumRange_mono
    intro b hb
    by_cases h : d a r (j+b) % 2 = 0
    · rw [h,Nat.mul_zero]
      exact Nat.zero_le _
    · rw [show d a r (j+b) % 2 = 1 by omega, Nat.mul_one]
      exact Nat.le_of_dvd (by omega) (div _ (by omega) (by omega))

/-- Any ordered disjoint collection of tested time intervals, with arbitrary
gaps and lengths. Every marked failure consumes a unit of height. -/
theorem segment_budget (a : Nat → Nat) (s : Nat) (b k w : Nat → Nat) (n : Nat)
    (fit : b n ≤ s) (order : ∀ i, i < n → b i + k i ≤ b (i+1))
    (unit : ∀ i, i < n → w i ≤ 1)
    (test : ∀ i, i < n → 0 < w i →
      0 < ones a (b i) (pathColumn a s (b i+k i)) (k i+1))
    (fail : ∀ i, i < n → 0 < w i → ¬ Paid a s (b i) (k i)) :
    sumRange w 0 n + value a s (b n) ≤ value a s (b 0) := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    have h := order n (by omega)
    have prev := ih (by omega) (fun i hi => order i (by omega))
      (fun i hi => unit i (by omega)) (fun i hi => test i (by omega))
      (fun i hi => fail i (by omega))
    have tail := down a s _ _ h fit
    have mid := down a s (b n) (b n + k n) (by omega) (by omega)
    rw [sumRange, Nat.zero_add]
    by_cases p : 0 < w n
    · have ne : value a s (b n+k n) ≠ value a s (b n) :=
        fun eq => fail n (by omega) p (paid_of_equal a s (b n) (k n)
          (by omega) (test n (by omega) p) eq)
      have := unit n (by omega)
      omega
    · omega

end Conjecture.OddSegmentMass

