import Conjecture.SublinearCap
import Conjecture.GreedyFootprint
import Conjecture.RootContent

namespace Conjecture.SingleAncestor

/-- The single larger-parent ancestor of `h s 0` on intermediate row `r ≤ s`,
following `GreedyFootprint.leaf` down `s - r` rows from column `0`. -/
def cutAncestor (r s : Nat) : Nat :=
  GreedyFootprint.leaf (h r) (s - r) 0

/-- Position and value bounds for the single cut ancestor `cutAncestor r s`. -/
theorem cutAncestor_bounds (r s : Nat) (hrs : r ≤ s) :
    cutAncestor r s ≤ s - r ∧ h s 0 ≤ h r (cutAncestor r s) := by
  have hb := GreedyFootprint.leaf_bounds (h r) (s - r) 0
  have hrestart : h s 0 = d (h r) (s - r) 0 := by
    change d h1 s 0 = d (d h1 r) (s - r) 0
    rw [← d_restart, show r + (s - r) = s by omega]
  rw [hrestart]
  exact ⟨by simpa [cutAncestor] using hb.2.1, hb.2.2⟩

/-- Column-0 larger-parent leaves are monotone nondecreasing in depth. -/
theorem leaf_zero_mono_depth (a : Nat → Nat) (t u : Nat) (htu : t ≤ u) :
    GreedyFootprint.leaf a t 0 ≤ GreedyFootprint.leaf a u 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, u = t + k := ⟨u - t, by omega⟩
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have hstep : GreedyFootprint.leaf a (t + k) 0 ≤ GreedyFootprint.leaf a (t + k + 1) 0 := by
      simp only [GreedyFootprint.leaf]
      split
      · exact Nat.le_refl _
      · exact GreedyFootprint.leaf_mono a (t + k) 0 1 (by omega)
    exact Nat.le_trans (ih (by omega)) hstep

/-- For any fixed cut row `r`, the selected ancestor `cutAncestor r s` moves
monotonically rightward as the apex depth `s` grows. -/
theorem cutAncestor_mono_depth (r s t : Nat) (hst : s ≤ t) :
    cutAncestor r s ≤ cutAncestor r t :=
  leaf_zero_mono_depth (h r) (s - r) (t - r) (by omega)

/-- Single-Ancestor strengthening of Observation R (pointwise): capping only the
single larger-parent ancestor `h r (cutAncestor r s) ≤ 2` — rather than the whole
base `0 ≤ i ≤ s - r` — already suffices with period exclusion up to `2 * r + 1`
to force `h s 0 ≤ 1`. -/
theorem halfRoot_le_one_of_single_ancestor (r s : Nat) (hrs : r ≤ s)
    (hanc : h r (cutAncestor r s) ≤ 2)
    (hno : ∀ P, 1 ≤ P → P ≤ 2 * r + 1 → ¬ SublinearCap.HasPrimeColorPeriod (s + 2) P) :
    h s 0 ≤ 1 := by
  have hrestart : h s 0 = d (h r) (s - r) 0 := by
    change d h1 s 0 = d (d h1 r) (s - r) 0
    rw [← d_restart, show r + (s - r) = s by omega]
  have hle2 : h s 0 ≤ 2 := Nat.le_trans (cutAncestor_bounds r s hrs).2 hanc
  by_cases h2 : h s 0 = 2
  · have hge := (cutAncestor_bounds r s hrs).2
    have heq : h r (GreedyFootprint.leaf (h r) (s - r) 0) = d (h r) (s - r) 0 := by
      change h r (cutAncestor r s) = d (h r) (s - r) 0
      omega
    have hdvd := GreedyFootprint.lossless_divides (h r) (s - r) 0 heq
    have heven : ∀ i, i ≤ s - r → h r i % 2 = 0 := by
      intro i hi
      have h2i : 2 ∣ h r i := by
        have h := hdvd i (Nat.zero_le _) (by omega)
        rwa [← hrestart, h2] at h
      exact Nat.mod_eq_zero_of_dvd h2i
    obtain ⟨m, hlo, hhi, hper⟩ := SublinearCap.even_row_hasPrimeColorPeriod r s hrs heven
    exact False.elim (hno (2 ^ m) (by omega) hhi hper)
  · omega

/-- Single-ancestor cap-2 predicate on a tail `s ≥ S0`: strictly weaker than
`SublinearCap.WindowCapTwo r S0`, checking only one column per apex `s`. -/
def SingleAncestorCapTwo (r : Nat → Nat) (S0 : Nat) : Prop :=
  ∀ s, S0 ≤ s → r s ≤ s ∧ h (r s) (cutAncestor (r s) s) ≤ 2

/-- `WindowCapTwo` implies `SingleAncestorCapTwo`. -/
theorem singleAncestorCapTwo_of_windowCapTwo (r : Nat → Nat) (S0 : Nat)
    (hwin : SublinearCap.WindowCapTwo r S0) : SingleAncestorCapTwo r S0 := by
  intro s hs
  obtain ⟨hrs, hcap⟩ := hwin s hs
  exact ⟨hrs, hcap (cutAncestor (r s) s) (cutAncestor_bounds (r s) s hrs).1⟩

/-- Single-Ancestor Observation R (tail form). -/
theorem singleAncestor_observation_R_tail (B : Nat → Nat) (N0 S0 : Nat) (r : Nat → Nat)
    (hNP : SublinearCap.NoShortPeriods B N0) (hanc : SingleAncestorCapTwo r S0)
    (hN0 : ∀ s, S0 ≤ s → N0 ≤ s + 2)
    (hB : ∀ s, S0 ≤ s → 2 * r s + 1 ≤ B (s + 2)) :
    ∀ s, S0 ≤ s → h s 0 ≤ 1 := by
  intro s hs
  obtain ⟨hrs, hcap⟩ := hanc s hs
  exact halfRoot_le_one_of_single_ancestor (r s) s hrs hcap
    (fun P hP hPr => hNP (s + 2) (hN0 s hs) P hP (Nat.le_trans hPr (hB s hs)))

/-- Single-Ancestor Observation R (rational-power tail form). -/
theorem singleAncestor_observation_R_power (p q N0 S0 : Nat) (r : Nat → Nat)
    (hNP : SublinearCap.NoShortPowerPeriods p q N0) (hanc : SingleAncestorCapTwo r S0)
    (hN0 : ∀ s, S0 ≤ s → N0 ≤ s + 2)
    (hpow : ∀ s, S0 ≤ s → (2 * r s + 1) ^ q ≤ (s + 2) ^ p) :
    ∀ s, S0 ≤ s → h s 0 ≤ 1 := by
  intro s hs
  obtain ⟨hrs, hcap⟩ := hanc s hs
  exact halfRoot_le_one_of_single_ancestor (r s) s hrs hcap
    (fun P hP hPr =>
      hNP (s + 2) (hN0 s hs) P hP (Nat.le_trans (Nat.pow_le_pow_left hPr q) (hpow s hs)))

/-- Eventual Gilbreath from `SingleAncestorCapTwo` and unbounded `NoShortPeriods`. -/
theorem singleAncestor_observation_R_eventual_gilbreath (B : Nat → Nat) (N0 S0 : Nat)
    (r : Nat → Nat)
    (hNP : SublinearCap.NoShortPeriods B N0) (hunb : ∀ M, ∃ N, N0 ≤ N ∧ M ≤ B N)
    (hanc : SingleAncestorCapTwo r S0)
    (hN0 : ∀ s, S0 ≤ s → N0 ≤ s + 2)
    (hB : ∀ s, S0 ≤ s → 2 * r s + 1 ≤ B (s + 2)) :
    ∃ K0, ∀ k, K0 ≤ k → d nthPrime k 0 = 1 :=
  SublinearCap.eventual_gilbreath_of_tail_binary B N0 S0 hNP hunb
    (singleAncestor_observation_R_tail B N0 S0 r hNP hanc hN0 hB)

/-- Eventual Gilbreath from `SingleAncestorCapTwo` and `NoShortPowerPeriods p q N0` (`1 ≤ p`). -/
theorem singleAncestor_observation_R_power_eventual_gilbreath (p q N0 S0 : Nat)
    (r : Nat → Nat)
    (hp : 1 ≤ p) (hNP : SublinearCap.NoShortPowerPeriods p q N0)
    (hanc : SingleAncestorCapTwo r S0)
    (hN0 : ∀ s, S0 ≤ s → N0 ≤ s + 2)
    (hpow : ∀ s, S0 ≤ s → (2 * r s + 1) ^ q ≤ (s + 2) ^ p) :
    ∃ K0, ∀ k, K0 ≤ k → d nthPrime k 0 = 1 :=
  SublinearCap.eventual_gilbreath_of_tail_binary_power p q N0 S0 hp hNP
    (singleAncestor_observation_R_power p q N0 S0 r hNP hanc hN0 hpow)

/-- Full Gilbreath conjecture from `GilbreathBelow X`, `NoShortPeriods`, and
`SingleAncestorCapTwo`. -/
theorem singleAncestor_observation_R_gilbreath (X : Nat) (B : Nat → Nat) (N0 S0 : Nat)
    (r : Nat → Nat)
    (hbelow : GilbreathBelow X) (hcov : S0 + 2 ≤ primeCountBelow X)
    (hNP : SublinearCap.NoShortPeriods B N0) (hanc : SingleAncestorCapTwo r S0)
    (hN0 : ∀ s, S0 ≤ s → N0 ≤ s + 2)
    (hB : ∀ s, S0 ≤ s → 2 * r s + 1 ≤ B (s + 2)) :
    GilbreathConjecture := by
  apply gilbreath_of_below_and_tail X hbelow
  intro s hs
  exact singleAncestor_observation_R_tail B N0 S0 r hNP hanc hN0 hB s (by omega)

/-- Rational-power variant of `singleAncestor_observation_R_gilbreath`. -/
theorem singleAncestor_observation_R_power_gilbreath (X p q N0 S0 : Nat) (r : Nat → Nat)
    (hbelow : GilbreathBelow X) (hcov : S0 + 2 ≤ primeCountBelow X)
    (hNP : SublinearCap.NoShortPowerPeriods p q N0) (hanc : SingleAncestorCapTwo r S0)
    (hN0 : ∀ s, S0 ≤ s → N0 ≤ s + 2)
    (hpow : ∀ s, S0 ≤ s → (2 * r s + 1) ^ q ≤ (s + 2) ^ p) :
    GilbreathConjecture := by
  apply gilbreath_of_below_and_tail X hbelow
  intro s hs
  exact singleAncestor_observation_R_power p q N0 S0 r hNP hanc hN0 hpow s (by omega)

/-- Invariance of the odd interval `[1, 2 * C - 1]`: once the full root is at most
`2 * C - 1` and all subsequent half-roots satisfy `h s 0 ≤ C`, the full root never
exceeds `2 * C - 1`. -/
theorem fullRoot_invariant_cap (C S0 : Nat) (hC : 1 ≤ C)
    (hcap : ∀ s, S0 ≤ s → h s 0 ≤ C)
    (hstart : d nthPrime (S0 + 1) 0 ≤ 2 * C - 1) :
    ∀ k, S0 + 1 ≤ k → d nthPrime k 0 ≤ 2 * C - 1 := by
  intro k hk
  obtain ⟨j, rfl⟩ : ∃ j, k = S0 + 1 + j := ⟨k - (S0 + 1), by omega⟩
  clear hk
  induction j with
  | zero => exact hstart
  | succ j ih =>
    have hstep := prime_left_step (S0 + j)
    have hodd : d nthPrime (S0 + 1 + j) 0 % 2 = 1 := prime_left_odd (by omega)
    have hle := hcap (S0 + j) (by omega)
    rw [show S0 + 1 + (j + 1) = (S0 + j) + 2 by omega, hstep,
      show (S0 + j) + 1 = S0 + 1 + j by omega]
    unfold absDiff
    omega

/-- Above the invariant cap `2 * C - 1`, a half-root cap `h s 0 ≤ C` prevents the
full root from rising; either it enters `[1, 2 * C - 1]` along `[T, t]` or it is
nonincreasing up to `t` and stays strictly above `2 * C - 1`. -/
private theorem fullRoot_above_cap_walk (C S0 T t : Nat) (hC : 1 ≤ C)
    (hcap : ∀ s, S0 ≤ s → h s 0 ≤ C) (hST : S0 ≤ T) (hTt : T ≤ t) :
    (∃ u, T ≤ u ∧ u ≤ t ∧ d nthPrime (u + 1) 0 ≤ 2 * C - 1) ∨
    (d nthPrime (t + 1) 0 ≤ d nthPrime (T + 1) 0 ∧ 2 * C + 1 ≤ d nthPrime (t + 1) 0) := by
  obtain ⟨j, rfl⟩ : ∃ j, t = T + j := ⟨t - T, by omega⟩
  induction j with
  | zero =>
    have hodd : d nthPrime (T + 1) 0 % 2 = 1 := prime_left_odd (by omega)
    simp only [Nat.add_zero]
    by_cases hle : d nthPrime (T + 1) 0 ≤ 2 * C - 1
    · exact Or.inl ⟨T, Nat.le_refl _, Nat.le_refl _, hle⟩
    · exact Or.inr ⟨Nat.le_refl _, by omega⟩
  | succ j ih =>
    rcases ih (by omega) with ⟨u, hu1, hu2, hle⟩ | ⟨hmono, hbig⟩
    · exact Or.inl ⟨u, hu1, by omega, hle⟩
    · have hstep := prime_left_step (T + j)
      have hz := hcap (T + j) (by omega)
      have hodd : d nthPrime (T + (j + 1) + 1) 0 % 2 = 1 := prime_left_odd (by omega)
      have hdec : d nthPrime (T + (j + 1) + 1) 0 ≤ d nthPrime (T + j + 1) 0 := by
        rw [show T + (j + 1) + 1 = (T + j) + 2 by omega, hstep]
        unfold absDiff
        omega
      by_cases hle : d nthPrime (T + (j + 1) + 1) 0 ≤ 2 * C - 1
      · exact Or.inl ⟨T + (j + 1), by omega, Nat.le_refl _, hle⟩
      · exact Or.inr ⟨Nat.le_trans hdec hmono, by omega⟩

/-- Bounded-limsup full-root theorem: an eventual half-root cap `h s 0 ≤ C` (`C ≥ 1`)
together with arbitrarily late odd half-roots forces `d nthPrime k 0 ≤ 2 * C - 1`
for all sufficiently large `k`. -/
theorem eventual_fullRoot_cap_of_half_cap_and_odd_visits (C S0 : Nat) (hC : 1 ≤ C)
    (hcap : ∀ s, S0 ≤ s → h s 0 ≤ C)
    (hodd : ∀ T, S0 ≤ T → ∃ t, T ≤ t ∧ h t 0 % 2 = 1) :
    ∃ K0, ∀ k, K0 ≤ k → d nthPrime k 0 ≤ 2 * C - 1 := by
  have descent : ∀ v T, S0 ≤ T → d nthPrime (T + 1) 0 = v →
      ∃ K0, ∀ k, K0 ≤ k → d nthPrime k 0 ≤ 2 * C - 1 := by
    intro v
    induction v using Nat.strongRecOn with
    | ind v ih =>
      intro T hT hv
      by_cases hle : d nthPrime (T + 1) 0 ≤ 2 * C - 1
      · exact ⟨T + 1, fullRoot_invariant_cap C T hC (fun s hs => hcap s (by omega)) hle⟩
      · obtain ⟨t, hTt, htodd⟩ := hodd T hT
        rcases fullRoot_above_cap_walk C S0 T t hC hcap hT hTt with
          ⟨u, hu1, _, hule⟩ | ⟨hmono, hbig⟩
        · exact ⟨u + 1, fullRoot_invariant_cap C u hC (fun s hs => hcap s (by omega)) hule⟩
        · have hstep := prime_left_step t
          have hzt := hcap t (by omega)
          have hdrop : d nthPrime ((t + 1) + 1) 0 + 2 ≤ d nthPrime (t + 1) 0 := by
            rw [show (t + 1) + 1 = t + 2 by omega, hstep]
            unfold absDiff
            omega
          exact ih (d nthPrime ((t + 1) + 1) 0) (by omega) (t + 1) (by omega) rfl
  exact descent (d nthPrime (S0 + 1) 0) S0 (Nat.le_refl _) rfl

/-- Bounded-limsup full-root theorem driven by a single-ancestor cap `C` and
unbounded `NoShortPeriods`. -/
theorem eventual_fullRoot_cap_of_single_ancestor (C : Nat) (B : Nat → Nat) (N0 S0 : Nat)
    (r : Nat → Nat) (hC : 1 ≤ C)
    (hNP : SublinearCap.NoShortPeriods B N0) (hunb : ∀ M, ∃ N, N0 ≤ N ∧ M ≤ B N)
    (hanc : ∀ s, S0 ≤ s → r s ≤ s ∧ h (r s) (cutAncestor (r s) s) ≤ C) :
    ∃ K0, ∀ k, K0 ≤ k → d nthPrime k 0 ≤ 2 * C - 1 := by
  apply eventual_fullRoot_cap_of_half_cap_and_odd_visits C S0 hC
  · intro s hs
    obtain ⟨hrs, hle⟩ := hanc s hs
    exact Nat.le_trans (cutAncestor_bounds (r s) s hrs).2 hle
  · intro T _
    obtain ⟨N, hN0, hBN⟩ := hunb (2 * T + 1)
    have hlt := SublinearCap.lt_of_noShortPeriods B N0 N (2 * T + 1) hNP hN0 (by omega) hBN
    let W := N - (T + 2)
    have hNW : T + W + 2 = N := by omega
    obtain ⟨t, ht1, _, htodd⟩ := SublinearCap.odd_visit_of_noShortPeriods B N0 T W
      hNP (by rw [hNW]; exact hN0) (by rw [hNW]; exact hBN)
    exact ⟨t, ht1, htodd⟩

/-- An eventual single-ancestor cap of `3` together with `PhaseRecurrence.ClassExits`
implies infinitely many unit full roots `d nthPrime (t + 1) 0 = 1`. -/
theorem infinitely_many_units_of_single_ancestor_three (exits : PhaseRecurrence.ClassExits)
    (S0 : Nat) (r : Nat → Nat)
    (hanc : ∀ s, S0 ≤ s → r s ≤ s ∧ h (r s) (cutAncestor (r s) s) ≤ 3) :
    ∀ L, ∃ t, max S0 L ≤ t ∧ RootContent.fullRoot t = 1 :=
  RootContent.prime_units_of_half_cap_three exits S0 (fun s hs =>
    Nat.le_trans (cutAncestor_bounds (r s) s (hanc s hs).1).2 (hanc s hs).2)

end Conjecture.SingleAncestor
