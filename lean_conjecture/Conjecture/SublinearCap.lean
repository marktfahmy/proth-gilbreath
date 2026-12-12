import Conjecture.Bridge
import Conjecture.Extremal
import Conjecture.ShallowPrimes

namespace Conjecture.SublinearCap

/-- The odd-prime mod-4 color word `c_1, ..., c_N`, indexed via `nthPrime (i + 1) % 4`
for `0 ≤ i < N`, has period `P ≥ 1`: every pair at offset `P` within the word agrees. -/
def HasPrimeColorPeriod (N P : Nat) : Prop :=
  1 ≤ P ∧ ∀ i, i + P < N → nthPrime (i + 1) % 4 = nthPrime (i + P + 1) % 4

/-- Absence of odd-prime mod-4 color periods up to `B N` for all word lengths `N ≥ N0`. -/
def NoShortPeriods (B : Nat → Nat) (N0 : Nat) : Prop :=
  ∀ N, N0 ≤ N → ∀ P, 1 ≤ P → P ≤ B N → ¬ HasPrimeColorPeriod N P

/-- Rational-power specialization of `NoShortPeriods` purely in `Nat`: rules out every
period `1 ≤ P` with `P ^ q ≤ N ^ p` (corresponding to `P ≤ N ^ (p / q)`) for `N ≥ N0`. -/
def NoShortPowerPeriods (p q N0 : Nat) : Prop :=
  ∀ N, N0 ≤ N → ∀ P, 1 ≤ P → P ^ q ≤ N ^ p → ¬ HasPrimeColorPeriod N P

/-- Window-settlement cap predicate: for every apex depth `s ≥ S0`, the intermediate row
`r s ≤ s` has its causal base `0 ≤ i ≤ s - r s` capped by `2`. -/
def WindowCapTwo (r : Nat → Nat) (S0 : Nat) : Prop :=
  ∀ s, S0 ≤ s → r s ≤ s ∧ ∀ i, i ≤ s - r s → h (r s) i ≤ 2

/-- Smallest exponent `m` with `n ≤ 2 ^ m` (for `n ≥ 1`). -/
def nextPow2Exp : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 =>
    let m := nextPow2Exp (n + 1)
    if n + 2 ≤ 2 ^ m then m else m + 1

theorem nextPow2Exp_spec (n : Nat) (hn : 1 ≤ n) :
    n ≤ 2 ^ nextPow2Exp n ∧ 2 ^ nextPow2Exp n < 2 * n := by
  match n with
  | 0 => omega
  | 1 => decide
  | n + 2 =>
    have ih := nextPow2Exp_spec (n + 1) (by omega)
    dsimp [nextPow2Exp]
    split
    · rename_i hle
      exact ⟨hle, by omega⟩
    · rename_i hgt
      have hpow : 2 ^ (nextPow2Exp (n + 1) + 1) = 2 * 2 ^ nextPow2Exp (n + 1) := by
        rw [Nat.pow_succ]
        omega
      omega

theorem exists_pow2_between (n : Nat) (hn : 1 ≤ n) :
    ∃ m, n ≤ 2 ^ m ∧ 2 ^ m < 2 * n :=
  ⟨nextPow2Exp n, nextPow2Exp_spec n hn⟩

/-- An even block `h r 0, ..., h r (s - r)` forces a dyadic period `2 ^ m ∈ [r + 1, 2 * r + 1]`
on the first `s + 2` odd-prime mod-4 colors. -/
theorem even_row_hasPrimeColorPeriod (r s : Nat) (hrs : r ≤ s)
    (heven : ∀ i, i ≤ s - r → h r i % 2 = 0) :
    ∃ m, r + 1 ≤ 2 ^ m ∧ 2 ^ m ≤ 2 * r + 1 ∧ HasPrimeColorPeriod (s + 2) (2 ^ m) := by
  obtain ⟨m, hlo, hhi⟩ := exists_pow2_between (r + 1) (by omega)
  refine ⟨m, hlo, by omega, by omega, ?_⟩
  intro i hi
  apply ShallowPrimes.even_block_prime_period r i m hlo
  intro j hj
  exact heven (i + j) (by omega)

/-- Core reduction behind Observation R: if row `r ≤ s` is capped by `2` across the causal
base of `h s 0` and the first `s + 2` odd-prime colors have no period `1 ≤ P ≤ 2 * r + 1`,
then `h s 0 ≤ 1`. -/
theorem halfRoot_le_one_of_noPeriod (r s : Nat) (hrs : r ≤ s)
    (hcap : ∀ i, i ≤ s - r → h r i ≤ 2)
    (hno : ∀ P, 1 ≤ P → P ≤ 2 * r + 1 → ¬ HasPrimeColorPeriod (s + 2) P) :
    h s 0 ≤ 1 := by
  have hrestart : h s 0 = d (h r) (s - r) 0 := by
    change d h1 s 0 = d (d h1 r) (s - r) 0
    rw [← d_restart, show r + (s - r) = s by omega]
  have hle2 : d (h r) (s - r) 0 ≤ 2 :=
    cone_cap (h r) (s - r) 0 2 (fun j _ hj => hcap j (by omega))
  by_cases h2 : d (h r) (s - r) 0 = 2
  · have hextr := extremal_seeds (h r) (s - r) 0 2
      (fun j _ hj => hcap j (by omega)) h2
    have heven : ∀ i, i ≤ s - r → h r i % 2 = 0 := by
      intro i hi
      rcases hextr i (by omega) (by omega) with h0 | h2' <;> omega
    obtain ⟨m, hlo, hhi, hper⟩ := even_row_hasPrimeColorPeriod r s hrs heven
    exact False.elim (hno (2 ^ m) (by omega) hhi hper)
  · omega

/-- Observation R (pointwise): a cap of `2` on the causal base at sublinear depth `r ≤ s`
together with `NoShortPeriods` forces the half-root `h s 0` to be binary. -/
theorem observation_R_pointwise (B : Nat → Nat) (N0 r s : Nat)
    (hNP : NoShortPeriods B N0) (hN0 : N0 ≤ s + 2) (hrs : r ≤ s)
    (hB : 2 * r + 1 ≤ B (s + 2)) (hcap : ∀ i, i ≤ s - r → h r i ≤ 2) :
    h s 0 ≤ 1 :=
  halfRoot_le_one_of_noPeriod r s hrs hcap
    (fun P hP hPr => hNP (s + 2) hN0 P hP (Nat.le_trans hPr hB))

/-- Observation R (tail form): uniform sublinear cap-2 windows imply binary half-roots
on the entire tail `s ≥ S0`. -/
theorem observation_R_tail (B : Nat → Nat) (N0 S0 : Nat) (r : Nat → Nat)
    (hNP : NoShortPeriods B N0)
    (hR : ∀ s, S0 ≤ s → N0 ≤ s + 2 ∧ r s ≤ s ∧ 2 * r s + 1 ≤ B (s + 2) ∧
      ∀ i, i ≤ s - r s → h (r s) i ≤ 2) :
    ∀ s, S0 ≤ s → h s 0 ≤ 1 := by
  intro s hs
  obtain ⟨hN0, hrs, hB, hcap⟩ := hR s hs
  exact observation_R_pointwise B N0 (r s) s hNP hN0 hrs hB hcap

/-- Observation R stated via the `WindowCapTwo` predicate. -/
theorem observation_R_of_windowCapTwo (B : Nat → Nat) (N0 S0 : Nat) (r : Nat → Nat)
    (hNP : NoShortPeriods B N0) (hwin : WindowCapTwo r S0)
    (hN0 : ∀ s, S0 ≤ s → N0 ≤ s + 2)
    (hB : ∀ s, S0 ≤ s → 2 * r s + 1 ≤ B (s + 2)) :
    ∀ s, S0 ≤ s → h s 0 ≤ 1 :=
  observation_R_tail B N0 S0 r hNP
    (fun s hs => ⟨hN0 s hs, (hwin s hs).1, hB s hs, (hwin s hs).2⟩)

/-- Observation R (pointwise rational-power specialization). -/
theorem observation_R_power_pointwise (p q N0 r s : Nat)
    (hNP : NoShortPowerPeriods p q N0) (hN0 : N0 ≤ s + 2) (hrs : r ≤ s)
    (hpow : (2 * r + 1) ^ q ≤ (s + 2) ^ p) (hcap : ∀ i, i ≤ s - r → h r i ≤ 2) :
    h s 0 ≤ 1 :=
  halfRoot_le_one_of_noPeriod r s hrs hcap
    (fun P hP hPr => hNP (s + 2) hN0 P hP (Nat.le_trans (Nat.pow_le_pow_left hPr q) hpow))

/-- Observation R (tail rational-power specialization): `(2 * r s + 1) ^ q ≤ (s + 2) ^ p`
with `NoShortPowerPeriods p q N0` forces binary half-roots for all `s ≥ S0`. -/
theorem observation_R_power (p q N0 S0 : Nat) (r : Nat → Nat)
    (hNP : NoShortPowerPeriods p q N0)
    (hR : ∀ s, S0 ≤ s → N0 ≤ s + 2 ∧ r s ≤ s ∧ (2 * r s + 1) ^ q ≤ (s + 2) ^ p ∧
      ∀ i, i ≤ s - r s → h (r s) i ≤ 2) :
    ∀ s, S0 ≤ s → h s 0 ≤ 1 := by
  intro s hs
  obtain ⟨hN0, hrs, hpow, hcap⟩ := hR s hs
  exact observation_R_power_pointwise p q N0 (r s) s hNP hN0 hrs hpow hcap

/-- A vertical run of even half-roots `h T 0, ..., h (T + W) 0` propagates horizontally to
an even block `h T 0, ..., h T W` in row `T`. -/
theorem vertical_even_to_horizontal (T W : Nat)
    (hvert : ∀ t, T ≤ t → t ≤ T + W → h t 0 % 2 = 0) :
    ∀ i, i ≤ W → h T i % 2 = 0 := by
  have aux : ∀ i T W, (∀ t, T ≤ t → t ≤ T + W → h t 0 % 2 = 0) →
      i ≤ W → h T i % 2 = 0 := by
    intro i
    induction i with
    | zero =>
      intro T W hv _
      exact hv T (by omega) (by omega)
    | succ i ih =>
      intro T W hv hi
      have hleft : h T i % 2 = 0 := ih T W hv (by omega)
      have hup : h (T + 1) i % 2 = 0 :=
        ih (T + 1) (W - 1) (fun t ht1 ht2 => hv t (by omega) (by omega)) (by omega)
      change absDiff (h T i) (h T (i + 1)) % 2 = 0 at hup
      rw [absDiff_bit, hleft] at hup
      omega
  exact fun i hi => aux i T W hvert hi

/-- Absence of periods up to `2 * T + 1` in the prefix of length `T + W + 2` forces an
odd half-root inside `[T, T + W]`. -/
theorem odd_visit_of_noPeriod (T W : Nat)
    (hno : ∀ P, 1 ≤ P → P ≤ 2 * T + 1 → ¬ HasPrimeColorPeriod (T + W + 2) P) :
    ∃ t, T ≤ t ∧ t ≤ T + W ∧ h t 0 % 2 = 1 := by
  apply Classical.byContradiction
  intro hnone
  have hvert : ∀ t, T ≤ t → t ≤ T + W → h t 0 % 2 = 0 := by
    intro t ht1 ht2
    by_cases he : h t 0 % 2 = 0
    · exact he
    · exact False.elim (hnone ⟨t, ht1, ht2, by omega⟩)
  have hhoriz : ∀ i, i ≤ (T + W) - T → h T i % 2 = 0 := by
    intro i hi
    exact vertical_even_to_horizontal T W hvert i (by omega)
  obtain ⟨m, hlo, hhi, hper⟩ := even_row_hasPrimeColorPeriod T (T + W) (by omega) hhoriz
  exact hno (2 ^ m) (by omega) hhi hper

/-- `NoShortPeriods` forces an odd half-root inside `[T, T + W]`. -/
theorem odd_visit_of_noShortPeriods (B : Nat → Nat) (N0 T W : Nat)
    (hNP : NoShortPeriods B N0) (hN0 : N0 ≤ T + W + 2) (hB : 2 * T + 1 ≤ B (T + W + 2)) :
    ∃ t, T ≤ t ∧ t ≤ T + W ∧ h t 0 % 2 = 1 :=
  odd_visit_of_noPeriod T W
    (fun P hP hPT => hNP (T + W + 2) hN0 P hP (Nat.le_trans hPT hB))

/-- `NoShortPowerPeriods` forces an odd half-root inside `[T, T + W]`. -/
theorem odd_visit_of_noShortPowerPeriods (p q N0 T W : Nat)
    (hNP : NoShortPowerPeriods p q N0) (hN0 : N0 ≤ T + W + 2)
    (hpow : (2 * T + 1) ^ q ≤ (T + W + 2) ^ p) :
    ∃ t, T ≤ t ∧ t ≤ T + W ∧ h t 0 % 2 = 1 :=
  odd_visit_of_noPeriod T W
    (fun P hP hPT => hNP (T + W + 2) hN0 P hP (Nat.le_trans (Nat.pow_le_pow_left hPT q) hpow))

/-- Any excluded positive period `P ≤ B N` must be strictly smaller than `N`, because
periods `P ≥ N` hold vacuously on a word of length `N`. -/
theorem lt_of_noShortPeriods (B : Nat → Nat) (N0 N P : Nat)
    (hNP : NoShortPeriods B N0) (hN0 : N0 ≤ N) (hP : 1 ≤ P) (hPB : P ≤ B N) :
    P < N := by
  by_cases hlt : P < N
  · exact hlt
  · exact False.elim (hNP N hN0 P hP hPB ⟨hP, fun i hi => by omega⟩)

/-- Once the full left root hits `1` at `T + 1`, binary half-roots from `T` onward lock it
at `1` forever. -/
theorem fullRoot_stays_one (T : Nat) (h1 : d nthPrime (T + 1) 0 = 1)
    (hcap : ∀ s, T ≤ s → h s 0 ≤ 1) :
    ∀ k, T + 1 ≤ k → d nthPrime k 0 = 1 := by
  intro k hk
  obtain ⟨j, rfl⟩ : ∃ j, k = T + 1 + j := ⟨k - (T + 1), by omega⟩
  clear hk
  induction j with
  | zero => exact h1
  | succ j ih =>
    have hstep := prime_left_step (T + j)
    have hle := hcap (T + j) (by omega)
    rw [show T + 1 + (j + 1) = (T + j) + 2 by omega, hstep,
      show (T + j) + 1 = T + 1 + j by omega, ih, absDiff]
    omega

/-- Exact one-step evolution of the odd full root when the half-root is binary: `h t 0 = 0`
preserves it, while `h t 0 = 1` keeps `1` fixed and decreases any root `≥ 3` by `2`. -/
theorem fullRoot_odd_descent_step (t : Nat) (hcap : h t 0 ≤ 1) :
    (h t 0 = 0 → d nthPrime (t + 2) 0 = d nthPrime (t + 1) 0) ∧
    (h t 0 = 1 → d nthPrime (t + 1) 0 = 1 → d nthPrime (t + 2) 0 = 1) ∧
    (h t 0 = 1 → 3 ≤ d nthPrime (t + 1) 0 → d nthPrime (t + 2) 0 + 2 = d nthPrime (t + 1) 0) := by
  have _ := hcap
  have hstep := prime_left_step t
  unfold absDiff at hstep
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    omega
  · intro h1 hr1
    omega
  · intro h1 hr3
    omega

/-- Along a binary tail `h s 0 ≤ 1`, the full left root is nonincreasing. -/
theorem fullRoot_nonincreasing (S0 : Nat) (htail : ∀ s, S0 ≤ s → h s 0 ≤ 1) :
    ∀ t u, S0 ≤ t → t ≤ u → d nthPrime (u + 1) 0 ≤ d nthPrime (t + 1) 0 := by
  intro t u ht htu
  obtain ⟨j, rfl⟩ : ∃ j, u = t + j := ⟨u - t, by omega⟩
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    have hstep := prime_left_step (t + j)
    have hle := htail (t + j) (by omega)
    have hodd : d nthPrime (t + j + 1) 0 % 2 = 1 := prime_left_odd (by omega)
    unfold absDiff at hstep
    have hdec : d nthPrime (t + (j + 1) + 1) 0 ≤ d nthPrime (t + j + 1) 0 := by
      rw [show t + (j + 1) + 1 = (t + j) + 2 by omega, hstep]
      omega
    exact Nat.le_trans hdec (ih (by omega))

/-- Binary half-roots on a tail `s ≥ S0` together with arbitrarily late odd half-roots
imply eventual Gilbreath (`d nthPrime k 0 = 1` for all `k ≥ K0`). -/
theorem eventual_gilbreath_of_tail_binary_and_odd_visits (S0 : Nat)
    (htail : ∀ s, S0 ≤ s → h s 0 ≤ 1)
    (hodd : ∀ T, S0 ≤ T → ∃ t, T ≤ t ∧ h t 0 % 2 = 1) :
    ∃ K0, ∀ k, K0 ≤ k → d nthPrime k 0 = 1 := by
  have descent : ∀ v T, S0 ≤ T → d nthPrime (T + 1) 0 = v →
      ∃ K0, ∀ k, K0 ≤ k → d nthPrime k 0 = 1 := by
    intro v
    induction v using Nat.strongRecOn with
    | ind v ih =>
      intro T hT hv
      by_cases h1 : d nthPrime (T + 1) 0 = 1
      · exact ⟨T + 1, fullRoot_stays_one T h1 (fun s hs => htail s (by omega))⟩
      · obtain ⟨t, hTt, htodd⟩ := hodd T hT
        have hmono := fullRoot_nonincreasing S0 htail T t hT hTt
        by_cases ht1 : d nthPrime (t + 1) 0 = 1
        · exact ⟨t + 1, fullRoot_stays_one t ht1 (fun s hs => htail s (by omega))⟩
        · have ht_oddroot : d nthPrime (t + 1) 0 % 2 = 1 := prime_left_odd (by omega)
          have htle := htail t (by omega)
          have htval : h t 0 = 1 := by omega
          have hdesc : d nthPrime ((t + 1) + 1) 0 + 2 = d nthPrime (t + 1) 0 :=
            (fullRoot_odd_descent_step t htle).2.2 htval (by omega)
          exact ih (d nthPrime ((t + 1) + 1) 0) (by omega) (t + 1) (by omega) rfl
  exact descent (d nthPrime (S0 + 1) 0) S0 (Nat.le_refl _) rfl

/-- Eventual Gilbreath from a binary tail `h s 0 ≤ 1` (`s ≥ S0`) and `NoShortPeriods`
with an unbounded period-exclusion function `B`. -/
theorem eventual_gilbreath_of_tail_binary (B : Nat → Nat) (N0 S0 : Nat)
    (hNP : NoShortPeriods B N0) (hunb : ∀ M, ∃ N, N0 ≤ N ∧ M ≤ B N)
    (htail : ∀ s, S0 ≤ s → h s 0 ≤ 1) :
    ∃ K0, ∀ k, K0 ≤ k → d nthPrime k 0 = 1 := by
  apply eventual_gilbreath_of_tail_binary_and_odd_visits S0 htail
  intro T _
  obtain ⟨N, hN0, hBN⟩ := hunb (2 * T + 1)
  have hlt := lt_of_noShortPeriods B N0 N (2 * T + 1) hNP hN0 (by omega) hBN
  let W := N - (T + 2)
  have hNW : T + W + 2 = N := by omega
  obtain ⟨t, ht1, _, htodd⟩ := odd_visit_of_noShortPeriods B N0 T W
    hNP (by rw [hNW]; exact hN0) (by rw [hNW]; exact hBN)
  exact ⟨t, ht1, htodd⟩

/-- Eventual Gilbreath from a binary tail and `NoShortPowerPeriods p q N0` (`1 ≤ p`). -/
theorem eventual_gilbreath_of_tail_binary_power (p q N0 S0 : Nat)
    (hp : 1 ≤ p) (hNP : NoShortPowerPeriods p q N0)
    (htail : ∀ s, S0 ≤ s → h s 0 ≤ 1) :
    ∃ K0, ∀ k, K0 ≤ k → d nthPrime k 0 = 1 := by
  apply eventual_gilbreath_of_tail_binary_and_odd_visits S0 htail
  intro T _
  let N := max N0 (max (T + 2) ((2 * T + 1) ^ q))
  have hN0 : N0 ≤ N := Nat.le_max_left _ _
  have hNT : T + 2 ≤ N := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hNpow1 : (2 * T + 1) ^ q ≤ N :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have hNpow2 : N ≤ N ^ p := by
    have h1 : N ^ 1 ≤ N ^ p := Nat.pow_le_pow_right (by omega : 0 < N) hp
    simpa only [Nat.pow_one] using h1
  let W := N - (T + 2)
  have hNW : T + W + 2 = N := by omega
  obtain ⟨t, ht1, _, htodd⟩ := odd_visit_of_noShortPowerPeriods p q N0 T W
    hNP (by rw [hNW]; exact hN0) (by rw [hNW]; exact Nat.le_trans hNpow1 hNpow2)
  exact ⟨t, ht1, htodd⟩

/-- Observation R + unbounded `NoShortPeriods` directly imply eventual Gilbreath. -/
theorem observation_R_eventual_gilbreath (B : Nat → Nat) (N0 S0 : Nat) (r : Nat → Nat)
    (hNP : NoShortPeriods B N0) (hunb : ∀ M, ∃ N, N0 ≤ N ∧ M ≤ B N)
    (hR : ∀ s, S0 ≤ s → N0 ≤ s + 2 ∧ r s ≤ s ∧ 2 * r s + 1 ≤ B (s + 2) ∧
      ∀ i, i ≤ s - r s → h (r s) i ≤ 2) :
    ∃ K0, ∀ k, K0 ≤ k → d nthPrime k 0 = 1 :=
  eventual_gilbreath_of_tail_binary B N0 S0 hNP hunb (observation_R_tail B N0 S0 r hNP hR)

/-- Observation R + `NoShortPowerPeriods p q N0` (`1 ≤ p`) directly imply eventual Gilbreath. -/
theorem observation_R_power_eventual_gilbreath (p q N0 S0 : Nat) (r : Nat → Nat)
    (hp : 1 ≤ p) (hNP : NoShortPowerPeriods p q N0)
    (hR : ∀ s, S0 ≤ s → N0 ≤ s + 2 ∧ r s ≤ s ∧ (2 * r s + 1) ^ q ≤ (s + 2) ^ p ∧
      ∀ i, i ≤ s - r s → h (r s) i ≤ 2) :
    ∃ K0, ∀ k, K0 ≤ k → d nthPrime k 0 = 1 :=
  eventual_gilbreath_of_tail_binary_power p q N0 S0 hp hNP
    (observation_R_power p q N0 S0 r hNP hR)

/-- Full Gilbreath conjecture from finite verification `GilbreathBelow X`, `NoShortPeriods`,
and Observation R covering every depth `s ≥ S0` with `S0 + 2 ≤ primeCountBelow X`. -/
theorem observation_R_gilbreath (X : Nat) (B : Nat → Nat) (N0 S0 : Nat) (r : Nat → Nat)
    (hbelow : GilbreathBelow X) (hcov : S0 + 2 ≤ primeCountBelow X)
    (hNP : NoShortPeriods B N0)
    (hR : ∀ s, S0 ≤ s → N0 ≤ s + 2 ∧ r s ≤ s ∧ 2 * r s + 1 ≤ B (s + 2) ∧
      ∀ i, i ≤ s - r s → h (r s) i ≤ 2) :
    GilbreathConjecture := by
  apply gilbreath_of_below_and_tail X hbelow
  intro s hs
  exact observation_R_tail B N0 S0 r hNP hR s (by omega)

/-- Rational-power variant of `observation_R_gilbreath`. -/
theorem observation_R_power_gilbreath (X p q N0 S0 : Nat) (r : Nat → Nat)
    (hbelow : GilbreathBelow X) (hcov : S0 + 2 ≤ primeCountBelow X)
    (hNP : NoShortPowerPeriods p q N0)
    (hR : ∀ s, S0 ≤ s → N0 ≤ s + 2 ∧ r s ≤ s ∧ (2 * r s + 1) ^ q ≤ (s + 2) ^ p ∧
      ∀ i, i ≤ s - r s → h (r s) i ≤ 2) :
    GilbreathConjecture := by
  apply gilbreath_of_below_and_tail X hbelow
  intro s hs
  exact observation_R_power p q N0 S0 r hNP hR s (by omega)

/-- Window-settlement interface to `observation_R_gilbreath`. -/
theorem observation_R_gilbreath_of_windowCapTwo (X : Nat) (B : Nat → Nat) (N0 S0 : Nat)
    (r : Nat → Nat)
    (hbelow : GilbreathBelow X) (hcov : S0 + 2 ≤ primeCountBelow X)
    (hNP : NoShortPeriods B N0) (hwin : WindowCapTwo r S0)
    (hN0 : ∀ s, S0 ≤ s → N0 ≤ s + 2)
    (hB : ∀ s, S0 ≤ s → 2 * r s + 1 ≤ B (s + 2)) :
    GilbreathConjecture :=
  observation_R_gilbreath X B N0 S0 r hbelow hcov hNP
    (fun s hs => ⟨hN0 s hs, (hwin s hs).1, hB s hs, (hwin s hs).2⟩)

/-- Window-settlement interface to `observation_R_power_gilbreath`. -/
theorem observation_R_power_gilbreath_of_windowCapTwo (X p q N0 S0 : Nat) (r : Nat → Nat)
    (hbelow : GilbreathBelow X) (hcov : S0 + 2 ≤ primeCountBelow X)
    (hNP : NoShortPowerPeriods p q N0) (hwin : WindowCapTwo r S0)
    (hN0 : ∀ s, S0 ≤ s → N0 ≤ s + 2)
    (hpow : ∀ s, S0 ≤ s → (2 * r s + 1) ^ q ≤ (s + 2) ^ p) :
    GilbreathConjecture :=
  observation_R_power_gilbreath X p q N0 S0 r hbelow hcov hNP
    (fun s hs => ⟨hN0 s hs, (hwin s hs).1, hpow s hs, (hwin s hs).2⟩)

end Conjecture.SublinearCap
