import Conjecture.Defs
import Conjecture.Extremal
import Conjecture.FoldInterval

namespace Conjecture.RootLyapunov

/-- Row-1 `cone_cap` bound: if every odd-prime half-gap `h1 j` with `j + 1 < k`
(i.e. gaps between `nthPrime 1, ..., nthPrime k`) is at most `H` (`H ≥ 1`), then
the `k`-th full left root satisfies `d nthPrime k 0 ≤ 2 * H - 1`. -/
theorem fullRoot_le_two_maxGap_sub_one (k H : Nat) (hk : 1 ≤ k) (hH : 1 ≤ H)
    (hcap : ∀ j, j + 1 < k → h1 j ≤ H) :
    d nthPrime k 0 ≤ 2 * H - 1 := by
  cases k with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      rw [prime_left_one]
      omega
    | succ s =>
      have hrestart : d nthPrime (s + 2) 0 = d (d nthPrime 1) (s + 1) 0 := by
        rw [← d_restart, show 1 + (s + 1) = s + 2 by omega]
      have hrow1 : ∀ j, 0 ≤ j → j ≤ 0 + (s + 1) → d nthPrime 1 j ≤ 2 * H := by
        intro j _ hj
        cases j with
        | zero =>
          rw [prime_left_one]
          omega
        | succ u =>
          have hhalf := prime_tail_half 0 u
          change d nthPrime 1 (u + 1) = 2 * h1 u at hhalf
          have hle := hcap u (by omega)
          omega
      have hbound : d nthPrime (s + 2) 0 ≤ 2 * H := by
        rw [hrestart]
        exact cone_cap (d nthPrime 1) (s + 1) 0 (2 * H) hrow1
      have hodd : d nthPrime (s + 2) 0 % 2 = 1 := prime_left_odd (by omega)
      change d nthPrime (s + 2) 0 ≤ 2 * H - 1
      omega

/-- Normalized excess `Z_s = (d nthPrime (s + 1) 0 - 1) / 2` of the `(s + 1)`-st odd full root. -/
def rootExcess (s : Nat) : Nat :=
  (d nthPrime (s + 1) 0 - 1) / 2

theorem fullRoot_eq_two_mul_rootExcess_add_one (s : Nat) :
    d nthPrime (s + 1) 0 = 2 * rootExcess s + 1 := by
  have hodd : d nthPrime (s + 1) 0 % 2 = 1 := prime_left_odd (by omega)
  unfold rootExcess
  omega

theorem rootExcess_eq_zero_iff (s : Nat) :
    rootExcess s = 0 ↔ d nthPrime (s + 1) 0 = 1 := by
  have h := fullRoot_eq_two_mul_rootExcess_add_one s
  omega

/-- Exact one-step recurrence `Z_{s + 1} = max (Z_s - z_s) (z_s - 1 - Z_s)` in `Nat`. -/
theorem rootExcess_step (s : Nat) :
    rootExcess (s + 1) = max (rootExcess s - h s 0) (h s 0 - 1 - rootExcess s) := by
  have h0 := fullRoot_eq_two_mul_rootExcess_add_one s
  have h1 := fullRoot_eq_two_mul_rootExcess_add_one (s + 1)
  have hstep := prime_left_step s
  rw [show s + 1 + 1 = s + 2 by omega] at h1
  unfold absDiff at hstep
  omega

/-- Unit/two service indicator `1_{1, 2}(z)` in the sharpened Lyapunov drift
`w(z) = 1_{1, 2}(z) - (z - 3)_+`. -/
def gain12 (z : Nat) : Nat :=
  if z = 1 ∨ z = 2 then 1 else 0

/-- Sharpened one-step Lyapunov drift at any nonunit root (`Z_s ≥ 1`):
`Z_{s + 1} + 1_{1, 2}(z_s) ≤ Z_s + (z_s - 3)_+`. -/
theorem rootExcess_sharpened_drift_step (s : Nat) (hpos : 1 ≤ rootExcess s) :
    rootExcess (s + 1) + gain12 (h s 0) ≤ rootExcess s + (h s 0 - 3) := by
  rw [rootExcess_step s]
  unfold gain12
  by_cases h12 : h s 0 = 1 ∨ h s 0 = 2
  · simp only [h12, ↓reduceIte]
    rcases h12 with h1 | h2 <;> omega
  · simp only [h12, ↓reduceIte]
    omega

/-- Finite sum `∑_{j = 0}^{K - 1} f (A + j)`. -/
def sumRange (f : Nat → Nat) (A : Nat) : Nat → Nat
  | 0 => 0
  | K + 1 => sumRange f A K + f (A + K)

theorem sumRange_mono (f g : Nat → Nat) (A K : Nat)
    (hle : ∀ j, j < K → f (A + j) ≤ g (A + j)) :
    sumRange f A K ≤ sumRange g A K := by
  induction K with
  | zero => exact Nat.le_refl _
  | succ K ih =>
    simp only [sumRange]
    have h1 := ih (fun j hj => hle j (by omega))
    have h2 := hle K (by omega)
    omega

theorem sumRange_add (f g : Nat → Nat) (A K : Nat) :
    sumRange (fun s => f s + g s) A K = sumRange f A K + sumRange g A K := by
  induction K with
  | zero => rfl
  | succ K ih =>
    simp only [sumRange, ih]
    omega

def sumGain12 (A K : Nat) : Nat := sumRange (fun s => gain12 (h s 0)) A K
def sumExcess3 (A K : Nat) : Nat := sumRange (fun s => h s 0 - 3) A K
def sumOddBit (A K : Nat) : Nat := sumRange (fun s => h s 0 % 2) A K
def sumExcess2 (A K : Nat) : Nat := sumRange (fun s => h s 0 - 2) A K

/-- Telescoping sharpened Lyapunov drift along any unit-free interval `[A, A + K)`. -/
theorem rootExcess_sharpened_drift_interval (A K : Nat)
    (hno : ∀ j, j < K → 1 ≤ rootExcess (A + j)) :
    rootExcess (A + K) + sumGain12 A K ≤ rootExcess A + sumExcess3 A K := by
  induction K with
  | zero =>
    simp [sumGain12, sumExcess3, sumRange]
  | succ K ih =>
    have hprev := ih (fun j hj => hno j (by omega))
    have hstep := rootExcess_sharpened_drift_step (A + K) (hno K (by omega))
    simp only [sumGain12, sumExcess3, sumRange] at hprev ⊢
    rw [show A + (K + 1) = (A + K) + 1 by omega]
    omega

/-- Return-to-unit certificate from the sharpened drift `w(z) = 1_{1, 2}(z) - (z - 3)_+`:
whenever the net service over `[A, A + K)` pays for `rootExcess A`, some full root in
`[A, A + K]` equals `1`. -/
theorem unit_visit_of_sharpened_drift (A K : Nat)
    (hcert : rootExcess A + sumExcess3 A K ≤ sumGain12 A K) :
    ∃ j, j ≤ K ∧ d nthPrime (A + j + 1) 0 = 1 := by
  apply Classical.byContradiction
  intro hnone
  have hpos : ∀ j, j ≤ K → 1 ≤ rootExcess (A + j) := by
    intro j hj
    by_cases hz : rootExcess (A + j) = 0
    · exact False.elim (hnone ⟨j, hj, (rootExcess_eq_zero_iff (A + j)).mp hz⟩)
    · omega
  have htel := rootExcess_sharpened_drift_interval A K (fun j hj => hpos j (by omega))
  have hend := hpos K (Nat.le_refl _)
  omega

/-- Pointwise comparison `w(z) ≥ (z mod 2) - (z - 2)_+`, written in `Nat`. -/
theorem gain12_ge_parity_sub_excess2 (z : Nat) :
    (z % 2) + (z - 3) ≤ gain12 z + (z - 2) := by
  unfold gain12
  by_cases h12 : z = 1 ∨ z = 2
  · simp only [h12, ↓reduceIte]
    rcases h12 with rfl | rfl <;> omega
  · simp only [h12, ↓reduceIte]
    omega

/-- Interval comparison between odd-bit/excess-2 drift and the sharpened drift. -/
theorem sumOddBit_add_sumExcess3_le (A K : Nat) :
    sumOddBit A K + sumExcess3 A K ≤ sumGain12 A K + sumExcess2 A K := by
  unfold sumOddBit sumExcess3 sumGain12 sumExcess2
  rw [← sumRange_add, ← sumRange_add]
  exact sumRange_mono _ _ A K (fun j _ => gain12_ge_parity_sub_excess2 (h (A + j) 0))

/-- Return-to-unit certificate using only odd-visit count and excess above `2`. -/
theorem unit_visit_of_odd_drift (A K : Nat)
    (hcert : rootExcess A + sumExcess2 A K ≤ sumOddBit A K) :
    ∃ j, j ≤ K ∧ d nthPrime (A + j + 1) 0 = 1 := by
  apply unit_visit_of_sharpened_drift A K
  have hcmp := sumOddBit_add_sumExcess3_le A K
  omega

/-- Contrapositive form used by the LOS conditional return alternative:
any unit-free interval `[A, A + K]` must pay at least `sumOddBit A K + 1` in
`rootExcess A + sumExcess2 A K`. -/
theorem no_units_excess2_lower (A K : Nat)
    (hno : ∀ j, j ≤ K → d nthPrime (A + j + 1) 0 ≠ 1) :
    sumOddBit A K + 1 ≤ rootExcess A + sumExcess2 A K := by
  by_cases h : rootExcess A + sumExcess2 A K ≤ sumOddBit A K
  · obtain ⟨j, hj, h1⟩ := unit_visit_of_odd_drift A K h
    exact False.elim (hno j hj h1)
  · omega

/-- Ordered tip-defect free-one lemma: whenever `x ≤ 1 + cs.sum`, the `FoldInterval.scan`
bound `endpointFold cs x ≤ 1 + scan cs 0` gives `(endpointFold cs x - 2) ≤ (scan cs 0 - 1)`,
so a tip defect of `1` incurs zero penalty in the parity-based return test. -/
theorem tip_defect_excess2_le_scan_sub_one (cs : List Nat) (x : Nat)
    (hx : x ≤ 1 + cs.sum) :
    endpointFold cs x - 2 ≤ FoldInterval.scan cs 0 - 1 := by
  have hbd := (FoldInterval.endpointFold_scan_range cs (endpointFold cs x)).mpr ⟨x, hx, rfl⟩
  omega

/-- Corridor return certificate: if `h (A + j) 0 ≤ 1 + Q (A + j)` along `[A, A + K)`,
it suffices that `rootExcess A + ∑ (Q s - 1) ≤ sumOddBit A K`. -/
theorem unit_visit_of_corridor_scan (A K : Nat) (Q : Nat → Nat)
    (hQ : ∀ j, j < K → h (A + j) 0 ≤ 1 + Q (A + j))
    (hcert : rootExcess A + sumRange (fun s => Q s - 1) A K ≤ sumOddBit A K) :
    ∃ j, j ≤ K ∧ d nthPrime (A + j + 1) 0 = 1 := by
  apply unit_visit_of_odd_drift A K
  have hle : sumExcess2 A K ≤ sumRange (fun s => Q s - 1) A K :=
    sumRange_mono _ _ A K (fun j hj => by have := hQ j hj; omega)
  omega

/-- Parity-relaxed directed path upper bound `U(r, t, i)` initialized at cut row `r`
by `h r i` and propagated upward using only the exact parity bits `h (r + t) _ % 2`. -/
def parityPathBound (r : Nat) : Nat → Nat → Nat
  | 0, i => h r i
  | t + 1, i =>
      max (parityPathBound r t i - h (r + t) (i + 1) % 2)
          (parityPathBound r t (i + 1) - h (r + t) i % 2)

/-- `parityPathBound r t i` is both a valid upper bound on `h (r + t) i` and preserves
the exact parity of `h (r + t) i` at every depth `t` and column `i`. -/
theorem parityPathBound_spec (r t i : Nat) :
    h (r + t) i ≤ parityPathBound r t i ∧
    parityPathBound r t i % 2 = h (r + t) i % 2 := by
  induction t generalizing i with
  | zero =>
    simp [parityPathBound]
  | succ t ih =>
    have ⟨hl_le, hl_par⟩ := ih i
    have ⟨hr_le, hr_par⟩ := ih (i + 1)
    have hstep : h (r + (t + 1)) i = absDiff (h (r + t) i) (h (r + t) (i + 1)) := by
      rw [show r + (t + 1) = (r + t) + 1 by omega]
      rfl
    rw [hstep]
    simp only [parityPathBound]
    unfold absDiff
    omega

/-- Service term `b_s · 1_{U_s ≤ 2}` in the parity-path relaxation `min(b_s, 3 - U_s)`. -/
def pathGain (b U : Nat) : Nat :=
  if U ≤ 2 then b else 0

/-- Pointwise dominance of the sharpened drift over the parity-path certificate:
`min(b_s, 3 - U_s) ≤ w(z_s)`, written in `Nat`. -/
theorem pathGain_le_gain12_of_parityPathBound (r t : Nat) :
    pathGain (h (r + t) 0 % 2) (parityPathBound r t 0) + (h (r + t) 0 - 3) ≤
      gain12 (h (r + t) 0) + (parityPathBound r t 0 - 3) := by
  have ⟨hle, hpar⟩ := parityPathBound_spec r t 0
  unfold pathGain gain12
  by_cases hU : parityPathBound r t 0 ≤ 2
  · simp only [hU, ↓reduceIte]
    by_cases h12 : h (r + t) 0 = 1 ∨ h (r + t) 0 = 2
    · simp only [h12, ↓reduceIte]
      rcases h12 with h1 | h2 <;> omega
    · simp only [h12, ↓reduceIte]
      omega
  · simp only [hU, ↓reduceIte]
    by_cases h12 : h (r + t) 0 = 1 ∨ h (r + t) 0 = 2 <;> simp only [h12, ↓reduceIte] <;> omega

/-- One-step root-excess drift controlled purely by the cut `r` and column-0 parities. -/
theorem rootExcess_step_of_parityPathBound (r t : Nat) (hpos : 1 ≤ rootExcess (r + t)) :
    rootExcess (r + t + 1) + pathGain (h (r + t) 0 % 2) (parityPathBound r t 0) ≤
      rootExcess (r + t) + (parityPathBound r t 0 - 3) := by
  have h1 := rootExcess_sharpened_drift_step (r + t) hpos
  have h2 := pathGain_le_gain12_of_parityPathBound r t
  omega

private theorem sumRange_shift (f : Nat → Nat) (r T K : Nat) :
    sumRange f (r + T) K = sumRange (fun t => f (r + t)) T K := by
  induction K with
  | zero => rfl
  | succ K ih =>
    simp only [sumRange, ih, Nat.add_assoc]

/-- Return-to-unit certificate on `[r + T, r + T + K]` using only `parityPathBound`
initialized at cut row `r` and the exact column-0 parities. -/
theorem unit_visit_of_parityPathBound (r T K : Nat)
    (hcert : rootExcess (r + T) + sumRange (fun t => parityPathBound r t 0 - 3) T K ≤
      sumRange (fun t => pathGain (h (r + t) 0 % 2) (parityPathBound r t 0)) T K) :
    ∃ j, j ≤ K ∧ d nthPrime (r + T + j + 1) 0 = 1 := by
  apply unit_visit_of_sharpened_drift (r + T) K
  have hcmp :
      sumRange (fun t => pathGain (h (r + t) 0 % 2) (parityPathBound r t 0)) T K +
        sumExcess3 (r + T) K ≤
      sumGain12 (r + T) K + sumRange (fun t => parityPathBound r t 0 - 3) T K := by
    unfold sumExcess3 sumGain12
    rw [sumRange_shift, sumRange_shift, ← sumRange_add, ← sumRange_add]
    exact sumRange_mono _ _ T K (fun j _ => pathGain_le_gain12_of_parityPathBound r (T + j))
  omega

end Conjecture.RootLyapunov
