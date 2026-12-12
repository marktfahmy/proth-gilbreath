import Conjecture.Extremal
import Conjecture.SublinearCap

namespace Conjecture.LinearStepdown

private theorem weightedWindow_eq_zero (ws : List Nat) (f : Nat → Nat) (i : Nat)
    (hf : ∀ j, j < ws.length → f (i + j) = 0) :
    weightedWindow ws f i = 0 := by
  induction ws generalizing i with
  | nil => rfl
  | cons w ws ih =>
    simp only [weightedWindow]
    have h0 : f i = 0 := by simpa using hf 0 (by simp)
    have hrest : weightedWindow ws f (i + 1) = 0 :=
      ih (i + 1) (fun j hj => by
        have h' := hf (j + 1) (by simp; omega)
        rwa [show i + (j + 1) = i + 1 + j by omega] at h')
    rw [h0, hrest, Nat.mul_zero, Nat.add_zero]

private theorem noOddPascal_of_noNonzero (a : Nat → Nat) (r i L M : Nat) (hM : 1 ≤ M)
    (hno : ¬ ((∀ j, j ≤ L → d a r (i + j) = 0 ∨ d a r (i + j) = M) ∧
      ∃ j, j ≤ L ∧ d a r (i + j) = M)) :
    ¬ ((∀ j, j ≤ L → d a r (i + j) = 0 ∨ d a r (i + j) = M) ∧
      weightedWindow (pascalWeights L) (topIndicator M (d a r)) i % 2 = 1) := by
  rintro ⟨hends, hpar⟩
  apply hno
  refine ⟨hends, ?_⟩
  apply Classical.byContradiction
  intro hnone
  have hzero : weightedWindow (pascalWeights L) (topIndicator M (d a r)) i = 0 := by
    apply weightedWindow_eq_zero
    intro j hj
    rw [pascalWeights_length] at hj
    have hjL : j ≤ L := by omega
    have h0 : d a r (i + j) = 0 := by
      rcases hends j hjL with h0 | hM'
      · exact h0
      · exact False.elim (hnone ⟨j, hjL, hM'⟩)
    unfold topIndicator
    rw [h0]
    have hne : (0 : Nat) ≠ M := by omega
    simp [hne]
  rw [hzero] at hpar
  omega

/-- Single amplitude drop step: if row `r` is bounded by `M ≥ 1` on `[0, W + L]` and no
length-`(L + 1)` window starting at `i ≤ W` is an odd-Pascal `{0, M}`-block, then row
`r + L` is bounded by `M - 1` on `[0, W]`. -/
theorem extremal_stepdown_row (a : Nat → Nat) (r L M W : Nat) (hM : 1 ≤ M)
    (hcap : ∀ j, j ≤ W + L → d a r j ≤ M)
    (hno : ∀ i, i ≤ W → ¬ ((∀ j, j ≤ L → d a r (i + j) = 0 ∨ d a r (i + j) = M) ∧
      weightedWindow (pascalWeights L) (topIndicator M (d a r)) i % 2 = 1)) :
    ∀ i, i ≤ W → d a (r + L) i ≤ M - 1 := by
  intro i hi
  rw [d_restart]
  have hcone : ∀ j, i ≤ j → j ≤ i + L → d a r j ≤ M :=
    fun j _ hj => hcap j (by omega)
  have hle : d (d a r) L i ≤ M := cone_cap (d a r) L i M hcone
  by_cases heq : d (d a r) L i = M
  · obtain ⟨hends, hpar⟩ := (extremal_iff (d a r) L i M (by omega) hcone).mp heq
    exact False.elim (hno i hi ⟨fun j hj => hends (i + j) (by omega) (by omega), hpar⟩)
  · omega

/-- Single amplitude drop step forbidding only non-zero `{0, M}`-blocks (all-zero blocks
remain unrestricted). -/
theorem extremal_stepdown_row_nonzero (a : Nat → Nat) (r L M W : Nat) (hM : 1 ≤ M)
    (hcap : ∀ j, j ≤ W + L → d a r j ≤ M)
    (hno : ∀ i, i ≤ W →
      ¬ ((∀ j, j ≤ L → d a r (i + j) = 0 ∨ d a r (i + j) = M) ∧
         ∃ j, j ≤ L ∧ d a r (i + j) = M)) :
    ∀ i, i ≤ W → d a (r + L) i ≤ M - 1 :=
  extremal_stepdown_row a r L M W hM hcap
    (fun i hi => noOddPascal_of_noNonzero a r i L M hM (hno i hi))

/-- Cumulative depth reached after `t` steps of a variable width schedule `w`. -/
def schedRow (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => schedRow w t + w t

theorem schedRow_mono (w : Nat → Nat) {s t : Nat} (hst : s ≤ t) :
    schedRow w s ≤ schedRow w t := by
  induction t with
  | zero =>
    have hs : s = 0 := by omega
    subst hs
    exact Nat.le_refl _
  | succ t ih =>
    by_cases he : s = t + 1
    · subst he
      exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (by simp [schedRow])

theorem schedRow_const (L t : Nat) : schedRow (fun _ => L) t = t * L := by
  induction t with
  | zero => simp [schedRow]
  | succ t ih => simp [schedRow, ih, Nat.succ_mul]

/-- Variable-width multi-step extremal stepdown: stepping `H - C` times with widths
`w 0, ..., w (H - C - 1)` reduces the amplitude cap from `H` to `C` on `[0, W]`. -/
theorem variable_stepdown (a : Nat → Nat) (w : Nat → Nat) (H C W : Nat) (hCH : C ≤ H)
    (hcap : ∀ j, j ≤ W + schedRow w (H - C) → a j ≤ H)
    (hno : ∀ t, t < H - C → ∀ i, i ≤ W + (schedRow w (H - C) - schedRow w (t + 1)) →
      ¬ ((∀ j, j ≤ w t → d a (schedRow w t) (i + j) = 0 ∨
          d a (schedRow w t) (i + j) = H - t) ∧
        weightedWindow (pascalWeights (w t))
          (topIndicator (H - t) (d a (schedRow w t))) i % 2 = 1)) :
    ∀ i, i ≤ W → d a (schedRow w (H - C)) i ≤ C := by
  have step : ∀ k, k ≤ H - C → ∀ i, i ≤ W + (schedRow w (H - C) - schedRow w k) →
      d a (schedRow w k) i ≤ H - k := by
    intro k
    induction k with
    | zero =>
      intro _ i hi
      simp only [schedRow, Nat.sub_zero] at hi ⊢
      exact hcap i hi
    | succ k ih =>
      intro hk
      have hmono : schedRow w (k + 1) ≤ schedRow w (H - C) := schedRow_mono w hk
      have hdrop := extremal_stepdown_row a (schedRow w k) (w k) (H - k)
        (W + (schedRow w (H - C) - schedRow w (k + 1))) (by omega)
        (fun j hj => ih (by omega) j (by simp only [schedRow] at hmono hj ⊢; omega))
        (hno k (by omega))
      intro i hi
      have hres := hdrop i hi
      simpa only [schedRow, show H - k - 1 = H - (k + 1) by omega] using hres
  intro i hi
  have hfinal := step (H - C) (Nat.le_refl _) i (by omega)
  simpa only [show H - (H - C) = C by omega] using hfinal

/-- Variable-width multi-step stepdown forbidding only non-zero `{0, H - t}`-blocks. -/
theorem variable_stepdown_nonzero (a : Nat → Nat) (w : Nat → Nat) (H C W : Nat) (hCH : C ≤ H)
    (hcap : ∀ j, j ≤ W + schedRow w (H - C) → a j ≤ H)
    (hno : ∀ t, t < H - C → ∀ i, i ≤ W + (schedRow w (H - C) - schedRow w (t + 1)) →
      ¬ ((∀ j, j ≤ w t → d a (schedRow w t) (i + j) = 0 ∨
          d a (schedRow w t) (i + j) = H - t) ∧
         ∃ j, j ≤ w t ∧ d a (schedRow w t) (i + j) = H - t)) :
    ∀ i, i ≤ W → d a (schedRow w (H - C)) i ≤ C :=
  variable_stepdown a w H C W hCH hcap
    (fun t ht i hi => noOddPascal_of_noNonzero a (schedRow w t) i (w t) (H - t)
      (by omega) (hno t ht i hi))

/-- Uniform linear-depth stepdown to cap `2`: `(H - 2) * L` rows suffice without any
zero-block hypothesis. -/
theorem linear_stepdown_cap_two (H L s : Nat) (hH : 2 ≤ H) (hdepth : (H - 2) * L ≤ s)
    (hcap : ∀ j, j ≤ s → h1 j ≤ H)
    (hno : ∀ t, t < H - 2 → ∀ i, i ≤ s - (t + 1) * L →
      ¬ ((∀ j, j ≤ L → h (t * L) (i + j) = 0 ∨ h (t * L) (i + j) = H - t) ∧
         ∃ j, j ≤ L ∧ h (t * L) (i + j) = H - t)) :
    ∀ i, i ≤ s - (H - 2) * L → h ((H - 2) * L) i ≤ 2 := by
  have hvar := variable_stepdown_nonzero h1 (fun _ => L) H 2 (s - (H - 2) * L) hH
    (fun j hj => by
      rw [schedRow_const] at hj
      exact hcap j (by omega))
    (fun t ht i hi => by
      rw [schedRow_const, schedRow_const] at hi
      have hle : (t + 1) * L ≤ (H - 2) * L := Nat.mul_le_mul_right L (by omega)
      rw [schedRow_const]
      exact hno t ht i (by omega))
  intro i hi
  have hres := hvar i hi
  rw [schedRow_const] at hres
  exact hres

/-- Uniform linear-depth stepdown to cap `1`: `(H - 1) * L` rows suffice. -/
theorem linear_stepdown_cap_one (H L s : Nat) (hH : 1 ≤ H) (hdepth : (H - 1) * L ≤ s)
    (hcap : ∀ j, j ≤ s → h1 j ≤ H)
    (hno : ∀ t, t < H - 1 → ∀ i, i ≤ s - (t + 1) * L →
      ¬ ((∀ j, j ≤ L → h (t * L) (i + j) = 0 ∨ h (t * L) (i + j) = H - t) ∧
         ∃ j, j ≤ L ∧ h (t * L) (i + j) = H - t)) :
    ∀ i, i ≤ s - (H - 1) * L → h ((H - 1) * L) i ≤ 1 := by
  have hvar := variable_stepdown_nonzero h1 (fun _ => L) H 1 (s - (H - 1) * L) hH
    (fun j hj => by
      rw [schedRow_const] at hj
      exact hcap j (by omega))
    (fun t ht i hi => by
      rw [schedRow_const, schedRow_const] at hi
      have hle : (t + 1) * L ≤ (H - 1) * L := Nat.mul_le_mul_right L (by omega)
      rw [schedRow_const]
      exact hno t ht i (by omega))
  intro i hi
  have hres := hvar i hi
  rw [schedRow_const] at hres
  exact hres

/-- Direct binary half-root consequence of `linear_stepdown_cap_one`. -/
theorem linear_stepdown_halfRoot_le_one (H L s : Nat) (hH : 1 ≤ H) (hdepth : (H - 1) * L ≤ s)
    (hcap : ∀ j, j ≤ s → h1 j ≤ H)
    (hno : ∀ t, t < H - 1 → ∀ i, i ≤ s - (t + 1) * L →
      ¬ ((∀ j, j ≤ L → h (t * L) (i + j) = 0 ∨ h (t * L) (i + j) = H - t) ∧
         ∃ j, j ≤ L ∧ h (t * L) (i + j) = H - t)) :
    h s 0 ≤ 1 := by
  have hrow := linear_stepdown_cap_one H L s hH hdepth hcap hno
  have hrestart : h s 0 = d (h ((H - 1) * L)) (s - (H - 1) * L) 0 := by
    change d h1 s 0 = d (d h1 ((H - 1) * L)) (s - (H - 1) * L) 0
    rw [← d_restart, show (H - 1) * L + (s - (H - 1) * L) = s by omega]
  rw [hrestart]
  exact binary_cone (h ((H - 1) * L)) (s - (H - 1) * L) 0 (fun j _ hj => hrow j (by omega))

/-- Absence of a non-zero `{0, M}`-block of length `L + 1` in row `r` starting at `i`. -/
def NoNonzeroTwoValuedBlock (r i L M : Nat) : Prop :=
  ¬ ((∀ j, j ≤ L → h r (i + j) = 0 ∨ h r (i + j) = M) ∧ ∃ j, j ≤ L ∧ h r (i + j) = M)

/-- Sharp explicit stepdown hypothesis `HStarStepdown`: for every apex depth `s ≥ S0`,
initial prime half-gaps up to `s` are bounded by `H s ≥ 2`, `(H s - 2) * L s ≤ s`, and
each scheduled step `t < H s - 2` avoids non-zero `{0, H s - t}`-blocks of length `L s + 1`. -/
def HStarStepdown (H L : Nat → Nat) (S0 : Nat) : Prop :=
  ∀ s, S0 ≤ s →
    2 ≤ H s ∧ (H s - 2) * L s ≤ s ∧
    (∀ j, j ≤ s → h1 j ≤ H s) ∧
    (∀ t, t < H s - 2 → ∀ i, i ≤ s - (t + 1) * L s →
      NoNonzeroTwoValuedBlock (t * L s) i (L s) (H s - t))

/-- `HStarStepdown` yields the `WindowCapTwo` predicate at linear depth `(H s - 2) * L s`. -/
theorem windowCapTwo_of_HStarStepdown (H L : Nat → Nat) (S0 : Nat)
    (hH : HStarStepdown H L S0) :
    SublinearCap.WindowCapTwo (fun s => (H s - 2) * L s) S0 := by
  intro s hs
  obtain ⟨h2, hdepth, hcap, hno⟩ := hH s hs
  exact ⟨hdepth, linear_stepdown_cap_two (H s) (L s) s h2 hdepth hcap hno⟩

/-- Eventual Gilbreath from `HStarStepdown` and unbounded `NoShortPeriods`. -/
theorem eventual_gilbreath_of_HStarStepdown (B H L : Nat → Nat) (N0 S0 : Nat)
    (hNP : SublinearCap.NoShortPeriods B N0)
    (hunb : ∀ M, ∃ N, N0 ≤ N ∧ M ≤ B N)
    (hH : HStarStepdown H L S0)
    (hN0 : ∀ s, S0 ≤ s → N0 ≤ s + 2)
    (hB : ∀ s, S0 ≤ s → 2 * ((H s - 2) * L s) + 1 ≤ B (s + 2)) :
    ∃ K0, ∀ k, K0 ≤ k → d nthPrime k 0 = 1 :=
  SublinearCap.eventual_gilbreath_of_tail_binary B N0 S0 hNP hunb
    (SublinearCap.observation_R_of_windowCapTwo B N0 S0 (fun s => (H s - 2) * L s)
      hNP (windowCapTwo_of_HStarStepdown H L S0 hH) hN0 hB)

/-- Rational-power eventual Gilbreath from `HStarStepdown` and `NoShortPowerPeriods`. -/
theorem eventual_gilbreath_of_HStarStepdown_power (p q N0 S0 : Nat) (H L : Nat → Nat)
    (hp : 1 ≤ p) (hNP : SublinearCap.NoShortPowerPeriods p q N0)
    (hH : HStarStepdown H L S0)
    (hN0 : ∀ s, S0 ≤ s → N0 ≤ s + 2)
    (hpow : ∀ s, S0 ≤ s → (2 * ((H s - 2) * L s) + 1) ^ q ≤ (s + 2) ^ p) :
    ∃ K0, ∀ k, K0 ≤ k → d nthPrime k 0 = 1 :=
  SublinearCap.observation_R_power_eventual_gilbreath p q N0 S0 (fun s => (H s - 2) * L s)
    hp hNP (fun s hs =>
      let hw := windowCapTwo_of_HStarStepdown H L S0 hH s hs
      ⟨hN0 s hs, hw.1, hpow s hs, hw.2⟩)

/-- Full Gilbreath conjecture from `GilbreathBelow X`, `HStarStepdown`, and `NoShortPeriods`. -/
theorem gilbreath_of_HStarStepdown (X : Nat) (B H L : Nat → Nat) (N0 S0 : Nat)
    (hbelow : GilbreathBelow X) (hcov : S0 + 2 ≤ primeCountBelow X)
    (hNP : SublinearCap.NoShortPeriods B N0)
    (hH : HStarStepdown H L S0)
    (hN0 : ∀ s, S0 ≤ s → N0 ≤ s + 2)
    (hB : ∀ s, S0 ≤ s → 2 * ((H s - 2) * L s) + 1 ≤ B (s + 2)) :
    GilbreathConjecture :=
  SublinearCap.observation_R_gilbreath_of_windowCapTwo X B N0 S0 (fun s => (H s - 2) * L s)
    hbelow hcov hNP (windowCapTwo_of_HStarStepdown H L S0 hH) hN0 hB

/-- Full Gilbreath conjecture from `GilbreathBelow X`, `HStarStepdown`, and
`NoShortPowerPeriods p q N0`. -/
theorem gilbreath_of_HStarStepdown_power (X p q N0 S0 : Nat) (H L : Nat → Nat)
    (hbelow : GilbreathBelow X) (hcov : S0 + 2 ≤ primeCountBelow X)
    (hNP : SublinearCap.NoShortPowerPeriods p q N0)
    (hH : HStarStepdown H L S0)
    (hN0 : ∀ s, S0 ≤ s → N0 ≤ s + 2)
    (hpow : ∀ s, S0 ≤ s → (2 * ((H s - 2) * L s) + 1) ^ q ≤ (s + 2) ^ p) :
    GilbreathConjecture :=
  SublinearCap.observation_R_power_gilbreath_of_windowCapTwo X p q N0 S0
    (fun s => (H s - 2) * L s) hbelow hcov hNP (windowCapTwo_of_HStarStepdown H L S0 hH)
    hN0 hpow

end Conjecture.LinearStepdown
