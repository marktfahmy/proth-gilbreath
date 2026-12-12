import Std

namespace Conjecture

def IsPrime (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ d : Nat, d ∣ n → d = 1 ∨ d = n

theorem isPrime_iff_bounded (n : Nat) :
    IsPrime n ↔ 2 ≤ n ∧ ∀ d ∈ List.range (n + 1), d ∣ n → d = 1 ∨ d = n := by
  constructor
  · exact fun ⟨hn, hd⟩ => ⟨hn, fun d _ => hd d⟩
  · rintro ⟨hn, hd⟩
    refine ⟨hn, fun d hdn => hd d ?_ hdn⟩
    have := Nat.le_of_dvd (by omega : 0 < n) hdn
    simp only [List.mem_range]
    omega

instance (n : Nat) : Decidable (IsPrime n) :=
  decidable_of_iff _ (isPrime_iff_bounded n).symm

theorem least_nat_witness {P : Nat → Prop} (hex : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  classical
  obtain ⟨a, ha⟩ := hex
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases h : ∃ b, b < a ∧ P b
    · obtain ⟨b, hb, hP⟩ := h
      exact ih b hb hP
    · exact ⟨a, ha, fun m hm => by
        apply Nat.le_of_not_gt
        intro hlt
        exact h ⟨m, hlt, hm⟩⟩

theorem prime_divisor_exists (n : Nat) (hn : 2 ≤ n) :
    ∃ p, IsPrime p ∧ p ∣ n := by
  obtain ⟨p, ⟨hp, hpn⟩, hmin⟩ :=
    least_nat_witness (P := fun q => 2 ≤ q ∧ q ∣ n)
      ⟨n, hn, Nat.dvd_refl n⟩
  refine ⟨p, ⟨hp, ?_⟩, hpn⟩
  intro q hqp
  by_cases h1 : q = 1
  · exact Or.inl h1
  · have hqpos := Nat.pos_of_dvd_of_pos hqp (by omega : 0 < p)
    have hqle := Nat.le_of_dvd (by omega : 0 < p) hqp
    have hpq := hmin q ⟨by omega, Nat.dvd_trans hqp hpn⟩
    exact Or.inr (by omega)

/-- The product of the positive integers through n. -/
def euclidProduct : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * euclidProduct n

theorem euclidProduct_pos (n : Nat) : 0 < euclidProduct n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (by omega) ih

theorem dvd_euclidProduct {q n : Nat} (hq : 0 < q) (hqn : q ≤ n) :
    q ∣ euclidProduct n := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold euclidProduct
    by_cases he : q = n + 1
    · subst q
      exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_mul_left_of_dvd (ih (by omega)) _

/-- Euclid's argument applied to n! + 1. -/
theorem prime_gt_exists (n : Nat) : ∃ p, n < p ∧ IsPrime p := by
  have hpos := euclidProduct_pos n
  obtain ⟨p, hp, hd⟩ := prime_divisor_exists (euclidProduct n + 1) (by omega)
  refine ⟨p, ?_, hp⟩
  have hp2 := hp.1
  apply Nat.lt_of_not_ge
  intro hle
  have hdprod := dvd_euclidProduct (by omega : 0 < p) hle
  have hd1 : p ∣ 1 := (Nat.dvd_add_iff_right hdprod).mpr hd
  have := Nat.le_of_dvd (by decide : 0 < 1) hd1
  omega

theorem nextPrime_exists (n : Nat) :
    ∃ p, (n < p ∧ IsPrime p) ∧ ∀ q, n < q ∧ IsPrime q → p ≤ q :=
  least_nat_witness (prime_gt_exists n)

noncomputable def primeBound (n : Nat) : Nat := Classical.choose (nextPrime_exists n)

theorem primeBound_spec (n : Nat) :
    (n < primeBound n ∧ IsPrime (primeBound n)) ∧
      ∀ q, n < q ∧ IsPrime q → primeBound n ≤ q :=
  Classical.choose_spec (nextPrime_exists n)

theorem primeBound_skip (n : Nat) (hn : ¬ IsPrime (n + 1)) :
    primeBound (n + 1) = primeBound n := by
  have hs := primeBound_spec n
  have ht := primeBound_spec (n + 1)
  have hne : primeBound n ≠ n + 1 := fun he => hn (he ▸ hs.1.2)
  exact Nat.le_antisymm (ht.2 _ ⟨by have := hs.1.1; omega, hs.1.2⟩)
    (hs.2 _ ⟨by have := ht.1.1; omega, ht.1.2⟩)

/-- Executable search. Only its termination proof uses the chosen Euclidean bound. -/
def nextPrime (n : Nat) : Nat :=
  if IsPrime (n + 1) then n + 1 else nextPrime (n + 1)
termination_by primeBound n - n
decreasing_by
  rename_i hm
  rw [primeBound_skip n hm]
  have := (primeBound_spec n).1.1
  omega

theorem nextPrime_eq_bound (n : Nat) : nextPrime n = primeBound n := by
  induction n using nextPrime.induct with
  | case1 n hp =>
    rw [nextPrime, ite_eq_left hp]
    have hs := primeBound_spec n
    have hlo := hs.1.1
    have hhi := hs.2 (n + 1) ⟨by omega, hp⟩
    omega
  | case2 n hp ih =>
    rw [nextPrime, ite_eq_right hp, ih, primeBound_skip n hp]

theorem nextPrime_spec (n : Nat) :
    (n < nextPrime n ∧ IsPrime (nextPrime n)) ∧
      ∀ q, n < q ∧ IsPrime q → nextPrime n ≤ q := by
  rw [nextPrime_eq_bound]
  exact primeBound_spec n

/-- Increasing enumeration obtained by repeatedly taking the least larger prime. -/
def nthPrime : Nat → Nat
  | 0 => 2
  | n + 1 => nextPrime (nthPrime n)

theorem nthPrime_zero : nthPrime 0 = 2 := rfl

theorem nthPrime_one : nthPrime 1 = 3 := by
  have h := nextPrime_spec 2
  have hlo := h.1.1
  have hhi := h.2 3 ⟨by decide, by decide⟩
  change nextPrime 2 = 3
  omega

theorem nthPrime_prime (n : Nat) : IsPrime (nthPrime n) := by
  cases n with
  | zero => change IsPrime 2; decide
  | succ n => exact (nextPrime_spec _).1.2

theorem nthPrime_lt_succ (n : Nat) : nthPrime n < nthPrime (n + 1) :=
  (nextPrime_spec _).1.1

theorem nthPrime_strict {i j : Nat} (hij : i < j) : nthPrime i < nthPrime j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with h | rfl
    · exact Nat.lt_trans (ih h) (nthPrime_lt_succ j)
    · exact nthPrime_lt_succ _

theorem nthPrime_lower (n : Nat) : n + 2 ≤ nthPrime n := by
  induction n with
  | zero => decide
  | succ n ih => have := nthPrime_lt_succ n; omega

theorem nthPrime_surjective {p : Nat} (hp : IsPrime p) : ∃ n, nthPrime n = p := by
  have hbound := nthPrime_lower p
  obtain ⟨n, hn, hmin⟩ := least_nat_witness (P := fun i => p ≤ nthPrime i)
    ⟨p, by omega⟩
  refine ⟨n, Nat.le_antisymm ?_ hn⟩
  cases n with
  | zero => exact hp.1
  | succ n =>
    have hlt : nthPrime n < p := by
      apply Nat.lt_of_not_ge
      intro h
      have := hmin n h
      omega
    exact (nextPrime_spec _).2 _ ⟨hlt, hp⟩

def EnumeratesPrimes (f : Nat → Nat) : Prop :=
  (∀ n, IsPrime (f n)) ∧ (∀ i j, i < j → f i < f j) ∧
    (∀ p, IsPrime p → ∃ n, f n = p)

theorem nthPrime_enumerates : EnumeratesPrimes nthPrime :=
  ⟨nthPrime_prime, fun _ _ => nthPrime_strict, fun _ => nthPrime_surjective⟩

theorem prime_enumeration_unique {f : Nat → Nat} (hf : EnumeratesPrimes f) :
    f = nthPrime := by
  obtain ⟨hprime, hlt, hall⟩ := hf
  funext n
  induction n with
  | zero =>
    obtain ⟨j, hj⟩ := hall 2 (by decide)
    have h2 := (hprime 0).1
    rw [nthPrime_zero]
    cases j with
    | zero => exact hj
    | succ j => have := hlt 0 (j + 1) (by omega); omega
  | succ n ih =>
    have hfn := hlt n (n + 1) (by omega)
    have hlo := (nextPrime_spec (nthPrime n)).2 (f (n + 1))
      ⟨by omega, hprime _⟩
    obtain ⟨j, hj⟩ := hall (nthPrime (n + 1)) (nthPrime_prime _)
    have hstep := nthPrime_lt_succ n
    have hjgt : n < j := by
      by_cases he : j = n
      · subst j; omega
      · by_cases hbefore : j < n
        · have := hlt _ _ hbefore; omega
        · omega
    change f (n + 1) = nextPrime (nthPrime n)
    apply Nat.le_antisymm _ hlo
    change f (n + 1) ≤ nthPrime (n + 1)
    by_cases he : j = n + 1
    · simpa [he] using Nat.le_of_eq hj
    · have := hlt (n + 1) j (by omega); omega

theorem exists_unique_prime_enumeration :
    ∃ f, EnumeratesPrimes f ∧ ∀ g, EnumeratesPrimes g → g = f :=
  ⟨nthPrime, nthPrime_enumerates, fun _ => prime_enumeration_unique⟩

def absDiff (a b : Nat) : Nat := (a - b) + (b - a)

def d (a : Nat → Nat) : Nat → Nat → Nat
  | 0, n => a n
  | k + 1, n => absDiff (d a k n) (d a k (n + 1))

def GilbreathConjecture : Prop :=
  ∀ k : Nat, 1 ≤ k → d nthPrime k 0 = 1

def h1 (i : Nat) : Nat := (nthPrime (i + 2) - nthPrime (i + 1)) / 2
def h (s i : Nat) : Nat := d h1 s i

theorem prime_tail_odd (i : Nat) : nthPrime (i + 1) % 2 = 1 := by
  have hp := nthPrime_prime (i + 1)
  have hl := nthPrime_lower (i + 1)
  by_cases hz : nthPrime (i + 1) % 2 = 0
  · have := hp.2 2 (Nat.dvd_of_mod_eq_zero hz)
    omega
  · omega

theorem absDiff_double (a b : Nat) : absDiff (2*a) (2*b) = 2 * absDiff a b := by
  unfold absDiff
  omega

theorem prime_tail_half (s i : Nat) : d nthPrime (s + 1) (i + 1) = 2 * h s i := by
  induction s generalizing i with
  | zero =>
    have ho := prime_tail_odd i
    have hn := prime_tail_odd (i + 1)
    have hlt := nthPrime_lt_succ (i + 1)
    change nthPrime (i + 2) % 2 = 1 at hn
    change nthPrime (i + 1) < nthPrime (i + 2) at hlt
    change absDiff (nthPrime (i + 1)) (nthPrime (i + 2)) = 2 * ((nthPrime (i + 2) - nthPrime (i + 1)) / 2)
    unfold absDiff
    omega
  | succ s ih =>
    change absDiff (d nthPrime (s + 1) (i + 1)) (d nthPrime (s + 1) (i + 1 + 1)) =
      2 * absDiff (h s i) (h s (i + 1))
    rw [ih i, ih (i + 1), absDiff_double]

theorem prime_left_one : d nthPrime 1 0 = 1 := by
  change absDiff (nthPrime 0) (nthPrime 1) = 1
  rw [nthPrime_zero, nthPrime_one]
  decide

theorem prime_left_step (s : Nat) :
    d nthPrime (s + 2) 0 = absDiff (d nthPrime (s + 1) 0) (2 * h s 0) := by
  change absDiff _ (d nthPrime (s + 1) (0 + 1)) = _
  rw [prime_tail_half s 0]

theorem prime_left_odd {k : Nat} (hk : 1 ≤ k) : d nthPrime k 0 % 2 = 1 := by
  cases k with
  | zero => omega
  | succ s =>
    induction s with
    | zero => rw [prime_left_one]
    | succ s ih =>
      have ho := ih (by omega)
      rw [prime_left_step, absDiff]
      omega

theorem gilbreath_iff_boundary :
    GilbreathConjecture ↔ ∀ s : Nat, h s 0 ≤ 1 := by
  constructor
  · intro hall s
    have hb := hall (s + 1) (by omega)
    have ha := hall (s + 2) (by omega)
    rw [prime_left_step, hb, absDiff] at ha
    omega
  · intro hh k hk
    cases k with
    | zero => omega
    | succ s =>
      induction s with
      | zero => exact prime_left_one
      | succ s ih =>
        have hb := ih (by omega)
        have hs := hh s
        rw [prime_left_step, hb, absDiff]
        omega

/-- Finite equivalent of the global criterion. N is the number of original inputs. -/
theorem left_prefix_iff_boundary (N : Nat) :
    (∀ k, 1 ≤ k → k < N → d nthPrime k 0 = 1) ↔
      ∀ s, s + 2 < N → h s 0 ≤ 1 := by
  constructor
  · intro hall s hs
    have hb := hall (s + 1) (by omega) (by omega)
    have ha := hall (s + 2) (by omega) hs
    rw [prime_left_step, hb, absDiff] at ha
    omega
  · intro hh
    have good : ∀ s, s + 1 < N → d nthPrime (s + 1) 0 = 1 := by
      intro s
      induction s with
      | zero => exact fun _ => prime_left_one
      | succ s ih =>
        intro hs
        have hb := ih (by omega)
        have hh0 := hh s hs
        rw [prime_left_step, hb, absDiff]
        omega
    intro k hk hN
    cases k with
    | zero => omega
    | succ s => exact good s hN

theorem first_defect_iff (s : Nat) :
    ((∀ k, 1 ≤ k → k < s + 2 → d nthPrime k 0 = 1) ∧ d nthPrime (s + 2) 0 ≠ 1) ↔
    ((∀ t, t < s → h t 0 ≤ 1) ∧ 2 ≤ h s 0) := by
  have pre := left_prefix_iff_boundary (s + 2)
  constructor
  · rintro ⟨hp, hbad⟩
    have hprev := hp (s + 1) (by omega) (by omega)
    rw [prime_left_step, hprev, absDiff] at hbad
    exact ⟨fun t ht => pre.mp hp t (by omega), by omega⟩
  · rintro ⟨hp, hbad⟩
    have hpre := pre.mpr (fun t ht => hp t (by omega))
    have hprev := hpre (s + 1) (by omega) (by omega)
    refine ⟨hpre, ?_⟩
    rw [prime_left_step, hprev, absDiff]
    omega

theorem nextPrime_eq_of_checked_interval {n p : Nat} (hnp : n < p) (hp : IsPrime p)
    (hempty : ∀ q ∈ List.range p, n < q → ¬ IsPrime q) : nextPrime n = p := by
  have hs := nextPrime_spec n
  have hle := hs.2 p ⟨hnp, hp⟩
  apply Nat.le_antisymm hle
  apply Nat.le_of_not_gt
  intro hlt
  exact hempty (nextPrime n) (List.mem_range.mpr hlt) hs.1.1 hs.1.2

theorem first_half_gaps : h1 0 = 1 ∧ h1 1 = 1 ∧ h1 2 = 2 := by
  have h2 : nthPrime 2 = 5 := by
    change nextPrime (nthPrime 1) = 5
    rw [nthPrime_one]
    exact nextPrime_eq_of_checked_interval (by decide) (by decide) (by decide)
  have h3 : nthPrime 3 = 7 := by
    change nextPrime (nthPrime 2) = 7
    rw [h2]
    exact nextPrime_eq_of_checked_interval (by decide) (by decide) (by decide)
  have h4 : nthPrime 4 = 11 := by
    change nextPrime (nthPrime 3) = 11
    rw [h3]
    exact nextPrime_eq_of_checked_interval (by decide) (by decide) (by decide)
  change (nthPrime 2 - nthPrime 1) / 2 = 1 ∧
    (nthPrime 3 - nthPrime 2) / 2 = 1 ∧ (nthPrime 4 - nthPrime 3) / 2 = 2
  rw [nthPrime_one, h2, h3, h4]
  decide

end Conjecture
