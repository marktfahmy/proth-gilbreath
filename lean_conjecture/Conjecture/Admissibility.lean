import Conjecture.Obstructions

namespace Conjecture.Admissibility

open Obstruction

/-- Omitting a residue for each prime is the translated-tuple admissibility
condition, applied here to the entire odd tail. -/
def AdmissibleTail (a : Nat → Nat) : Prop :=
  ∀ q, IsPrime q → ∃ r, r < q ∧ ∀ i, a i % q ≠ r

def quad (n : Nat) : Nat := 3 + n * (n+1)

theorem quad_succ (n : Nat) : quad (n+1) = quad n + 2*(n+1) := by
  simp only [quad, Nat.mul_succ, Nat.succ_mul]
  omega

theorem quad_mod (n q : Nat) : quad (n%q) % q = quad n % q := by
  simp [quad, Nat.add_mod, Nat.mul_mod]

theorem quad_omits_residue (q : Nat) (hq : 2 ≤ q) :
    ∃ r, r < q ∧ ∀ n, quad n % q ≠ r := by
  let residues := (List.range (q-1)).map (fun j => quad j % q)
  have image (n : Nat) : quad n % q ∈ residues := by
    have hr := Nat.mod_lt n (by omega : 0 < q)
    by_cases h : n%q < q-1
    · exact List.mem_map.mpr ⟨n%q, List.mem_range.mpr h, quad_mod n q⟩
    · have he : n%q = q-1 := by omega
      have same : quad n % q = quad 0 % q := by
        rw [← quad_mod n q, he]
        simp [quad, show q-1+1=q by omega, Nat.add_mod]
      exact List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), same.symm⟩
  apply Classical.byContradiction
  intro hn
  have incl : List.range q ⊆ residues := by
    intro r hr
    have he : ∃ n, quad n % q = r := by
      apply Classical.byContradiction
      intro h
      exact hn ⟨r, List.mem_range.mp hr, fun i hi => h ⟨i,hi⟩⟩
    obtain ⟨n,rfl⟩ := he
    exact image n
  have hl := List.Nodup.length_le_of_subset List.nodup_range incl
  simp [residues] at hl
  omega

/-- Positive half-gaps after skipping just the quadratic value at odd-tail
index m+1. The two neighboring gaps merge. -/
def quadGap (m i : Nat) : Nat :=
  if i<m then i+1 else if i=m then 2*m+3 else i+2

theorem quadGap_lift (m i : Nat) :
    liftGap (quadGap m) (i+1) = quad (if i≤m then i else i+1) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change liftGap (quadGap m) (i+1) + 2*quadGap m i = _
    rw [ih]
    by_cases h : i<m
    · simp [quadGap, h, show i≤m by omega, show i+1≤m by omega, quad_succ]
    · by_cases he : i=m
      · subst i
        simp only [Nat.le_refl, ite_true, show ¬m+1≤m by omega, ite_false, quadGap,
          Nat.lt_irrefl, quad_succ]
        omega
      · have h₁ : ¬ i ≤ m := by omega
        have h₂ : ¬ i+1 ≤ m := by omega
        simp [quadGap, h, he, h₁, h₂, quad_succ]

theorem quadGap_admissible (m : Nat) :
    AdmissibleTail (fun i => liftGap (quadGap m) (i+1)) := by
  intro q hp
  obtain ⟨r,hr,miss⟩ := quad_omits_residue q hp.1
  refine ⟨r,hr,fun i => ?_⟩
  change liftGap (quadGap m) (i+1) % q ≠ r
  rw [quadGap_lift]
  apply miss

theorem affine_flat (s i : Nat) : d (fun j => j+1) (s+2) i = 0 := by
  induction s generalizing i with
  | zero => simp [d, absDiff]
  | succ s ih =>
    change absDiff (d _ (s+2) i) (d _ (s+2) (i+1)) = 0
    rw [ih, ih]
    rfl

theorem quadGap_prefix (m s i : Nat) (hi : i+s < m) :
    d (quadGap m) s i = d (fun j => j+1) s i :=
  triangle_congr s i (fun j _ hj => by simp [quadGap, show j<m by omega])

theorem quadGap_wave (m s i : Nat) (hi : i+(s+2) = m) :
    d (quadGap m) (s+2) i = m+2 := by
  induction s generalizing i with
  | zero =>
    simp only [d]
    simp [quadGap, show i<m by omega, show i+1<m by omega, show i+1+1=m by omega, absDiff]
    omega
  | succ s ih =>
    change absDiff (d _ (s+2) i) (d _ (s+2) (i+1)) = m+2
    rw [quadGap_prefix m (s+2) i (by omega), affine_flat, ih (i+1) (by omega)]
    simp [absDiff]

theorem quadGap_first_failure (m : Nat) (hm : 2 ≤ m) :
    (∀ k, 1 ≤ k → k ≤ m+1 → d (liftGap (quadGap m)) k 0 = 1) ∧
    d (liftGap (quadGap m)) (m+2) 0 = 2*m+3 := by
  have hbad := quadGap_wave m (m-2) 0 (by omega)
  rw [show m-2+2=m by omega] at hbad
  have good (s : Nat) (hs : s < m) : d (quadGap m) s 0 ≤ 1 := by
    rw [quadGap_prefix m s 0 (by omega)]
    match s with
    | 0 | 1 => decide
    | t+2 => rw [affine_flat]; omega
  obtain ⟨before,atFault,_⟩ := first_bad_liftGap _ m good (by omega)
  exact ⟨before, by rw [atFault,hbad]; omega⟩

theorem quad_square_estimate (i : Nat) : (4*i+6)^2 ≤ 22*quad i := by
  unfold quad
  match i with
  | 0 | 1 | 2 | 3 => decide
  | k+4 => grind

/-- A value-based square-root gap bound holds even at the deleted point. -/
theorem quadGap_square_bound (m i : Nat) :
    (liftGap (quadGap m) (i+2)-liftGap (quadGap m) (i+1))^2 ≤
      22 * liftGap (quadGap m) (i+1) := by
  have h : 2*quadGap m i ≤ 4*i+6 := by
    simp only [quadGap]; repeat' split
    all_goals omega
  change (_+2*quadGap m i-_)^2 ≤ _
  rw [Nat.add_sub_cancel_left, quadGap_lift]
  have hs : (2*quadGap m i)^2 ≤ (4*i+6)^2 := Nat.pow_le_pow_left h 2
  have hq := quad_square_estimate i
  split
  · omega
  · rw [quad_succ]; omega

/-- The first failure in the m=2 witness makes the integer constant 22 optimal
for this specific family. -/
theorem quadGap_square_sharp :
    21*liftGap (quadGap 2) 3 <
      (liftGap (quadGap 2) 4-liftGap (quadGap 2) 3)^2 := by decide

theorem admissible_delayed_obstruction (m : Nat) (hm : 2 ≤ m) :
    ∃ a : Nat → Nat, a 0=2 ∧ a 1=3 ∧ AdmissibleTail (fun i => a (i+1)) ∧
      (∀ i, a i < a (i+1)) ∧ (∀ i, a (i+2)-a (i+1) ≤ 4*i+6) ∧
      (∀ i, (a (i+2) - a (i+1))^2 ≤ 22*a (i+1)) ∧
      (∀ k, 1 ≤ k → k ≤ m+1 → d a k 0 = 1) ∧ d a (m+2) 0 = 2*m+3 := by
  refine ⟨liftGap (quadGap m), rfl, rfl, quadGap_admissible m, ?_, ?_,
    quadGap_square_bound m, quadGap_first_failure m hm⟩
  · intro i
    cases i with
    | zero => exact (by decide : 2 < 3)
    | succ i =>
      change _ < liftGap (quadGap m) (i+1) + 2*quadGap m i
      unfold quadGap
      repeat' split
      all_goals omega
  · intro i
    change _ + 2*quadGap m i - _ ≤ 4*i+6
    simp only [Nat.add_sub_cancel_left, quadGap]
    repeat' split
    all_goals omega

/-- Each length of consecutive missing values recurs along a whole arithmetic
progression of starting points. A divisor of K+1 makes a shift by the old
period K act as subtraction of one modulo the new prime. -/
theorem admissible_holes (a : Nat → Nat) (ha : AdmissibleTail a) (L : Nat) :
    ∃ B K, 0 < K ∧ ∀ u j, j<L → ∀ n, a n ≠ B+u*K+j := by
  induction L with
  | zero => exact ⟨0,1,by decide,fun _ _ h => by omega⟩
  | succ L ih =>
    obtain ⟨A,K,hK,holes⟩ := ih
    obtain ⟨q, hp, hq⟩ := prime_divisor_exists (K+1) (by omega)
    obtain ⟨r, hr, missing⟩ := ha q hp
    let c := A+L+q-r
    have shift : A+c*K+L+q = r+c*(K+1) := by
      rw [Nat.mul_succ]
      dsimp [c]
      omega
    have base : (A+c*K+L)%q = r := by
      rw [← Nat.add_mod_right (A+c*K+L) q, shift,
          Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd hq c)]
      simp [Nat.mod_eq_of_lt hr]
    refine ⟨A+c*K,K*q,Nat.mul_pos hK (by have := hp.1; omega),?_⟩
    intro u j hj n
    by_cases hj' : j<L
    · have h := holes (c+u*q) j hj' n
      simpa [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm q K,Nat.add_assoc] using h
    · have he : j=L := by omega
      subst j
      intro hn
      apply missing n
      rw [hn, show A+c*K+u*(K*q)+L = (A+c*K+L)+(u*K)*q by
        rw [← Nat.mul_assoc]; omega, Nat.add_mul_mod_self_right, base]

theorem admissible_gaps_unbounded (a : Nat → Nat) (ha : AdmissibleTail a)
    (inc : ∀ i, a i < a (i+1)) (M : Nat) : ∃ i, M < a (i+1)-a i := by
  obtain ⟨B,K,hK,holes⟩ := admissible_holes a ha (M+1)
  let start := B+(a 0+1)*K
  have hstart : a 0 < start := by
    have h := Nat.mul_le_mul_left (a 0+1) (show 1≤K by omega)
    dsimp [start]
    omega
  have lower (n : Nat) : n≤a n := by
    induction n with
    | zero => omega
    | succ n ih => have := inc n; omega
  obtain ⟨j, hj, hjmin⟩ := least_nat_witness (P := fun j => start ≤ a j)
    ⟨start, lower start⟩
  cases j with
  | zero => omega
  | succ j =>
    have hpre : a j < start := by
      apply Nat.lt_of_not_ge
      intro h
      have := hjmin j h
      omega
    by_cases h : a (j+1)-start < M+1
    · have hm := holes (a 0+1) (a (j+1)-start) h (j+1)
      change a (j+1) ≠ start+(a (j+1)-start) at hm
      omega
    · exact ⟨j, by omega⟩

end Conjecture.Admissibility
