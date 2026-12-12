import Conjecture.Defs

namespace Conjecture.Obstruction

theorem triangle_congr {a b : Nat → Nat} (t i : Nat)
    (ha : ∀ j, i ≤ j → j ≤ i + t → a j = b j) : d a t i = d b t i := by
  induction t generalizing i with
  | zero => exact ha i (by omega) (by omega)
  | succ t ih =>
    change absDiff (d a t i) (d a t (i+1)) = absDiff (d b t i) (d b t (i+1))
    rw [ih i (fun j hj hk => ha j hj (by omega)),
        ih (i+1) (fun j hj hk => ha j (by omega) (by omega))]

theorem constant_erosion {a : Nat → Nat} (s i c : Nat)
    (hc : ∀ j, i ≤ j → j ≤ i + s + 1 → a j = c) : d a (s+1) i = 0 := by
  induction s generalizing i with
  | zero =>
    change absDiff (a i) (a (i+1)) = 0
    rw [hc i (by omega) (by omega), hc (i+1) (by omega) (by omega)]
    simp [absDiff]
  | succ s ih =>
    change absDiff (d a (s+1) i) (d a (s+1) (i+1)) = 0
    rw [ih i (fun j hj hk => hc j hj (by omega)),
        ih (i+1) (fun j hj hk => hc j (by omega) (by omega))]
    decide

theorem constant_prefix_edge {a : Nat → Nat} (s i c : Nat)
    (hc : ∀ j, i ≤ j → j < i+s+1 → a j = c) :
    d a (s+1) i = absDiff c (a (i+s+1)) := by
  induction s generalizing i with
  | zero =>
    change absDiff (a i) (a (i+1)) = _
    rw [hc i (by omega) (by omega)]
  | succ s ih =>
    change absDiff (d a (s+1) i) (d a (s+1) (i+1)) = _
    rw [constant_erosion s i c (fun j hj hk => hc j hj (by omega)),
        ih (i+1) (fun j hj hk => hc j (by omega) (by omega))]
    rw [show i+1+s+1=i+(s+1)+1 by omega]
    simp [absDiff]

/-- Increasing whenever all the half-gaps are positive. -/
def liftGap (g : Nat → Nat) : Nat → Nat
  | 0 => 2
  | 1 => 3
  | i+2 => liftGap g (i+1) + 2*g i

theorem liftGap_right (g : Nat → Nat) (s i : Nat) :
    d (liftGap g) (s+1) (i+1) = 2*d g s i := by
  induction s generalizing i with
  | zero =>
    change absDiff (liftGap g (i+1)) (liftGap g (i+1)+2*g i) = 2*g i
    simp [absDiff]
  | succ s ih =>
    change absDiff (d (liftGap g) (s+1) (i+1))
      (d (liftGap g) (s+1) (i+1+1)) = 2*absDiff (d g s i) (d g s (i+1))
    rw [ih i, ih (i+1), absDiff_double]

theorem liftGap_left_step (g : Nat → Nat) (s : Nat) :
    d (liftGap g) (s+2) 0 = absDiff (d (liftGap g) (s+1) 0) (2*d g s 0) := by
  change absDiff _ (d (liftGap g) (s+1) (0+1)) = _
  rw [liftGap_right]

theorem liftGap_good_prefix (g : Nat → Nat) (m : Nat)
    (H : ∀ s, s < m → d g s 0 ≤ 1) :
    d (liftGap g) (m+1) 0 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [liftGap_left_step, ih (fun s hs => H s (by omega)), absDiff]
    have := H m (by omega)
    omega

theorem first_bad_liftGap (g : Nat → Nat) (m : Nat)
    (good : ∀ s, s < m → d g s 0 ≤ 1) (bad : 2 ≤ d g m 0) :
    (∀ k, 1 ≤ k → k ≤ m+1 → d (liftGap g) k 0 = 1) ∧
    d (liftGap g) (m+2) 0 = 2*d g m 0 - 1 ∧ 3 ≤ d (liftGap g) (m+2) 0 := by
  constructor
  · intro k hk hu
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact liftGap_good_prefix g s (fun t ht => good t (by omega))
  · rw [liftGap_left_step, liftGap_good_prefix g m good, absDiff]
    omega

/-- The tail to the right of the first changed half-gap is unrestricted. -/
theorem delayed_two_six_wave (g : Nat → Nat) (m : Nat)
    (ones : ∀ j, j ≤ m → g j = 1) (three : g (m+1) = 3) :
    (∀ k, 1 ≤ k → k ≤ m+2 → d (liftGap g) k 0 = 1) ∧
    d (liftGap g) (m+3) 0 = 3 := by
  have good : ∀ s, s < m+1 → d g s 0 ≤ 1 := by
    intro s hs
    cases s with
    | zero => change g 0 ≤ 1; rw [ones 0 (by omega)]; decide
    | succ s =>
      rw [constant_erosion s 0 1 (fun j _ hj => ones j (by omega))]
      decide
  have edge : d g (m+1) 0 = 2 := by
    rw [constant_prefix_edge m 0 1 (fun j _ hj => ones j (by omega))]
    simp [three, absDiff]
  obtain ⟨hgood,hbad,_⟩ := first_bad_liftGap g (m+1) good (by omega)
  rw [edge] at hbad
  exact ⟨hgood, hbad⟩

def diagonalCost (a : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | t+1, i => d a t i + diagonalCost a t (i+1)

theorem diagonal_cost_congr {a b : Nat → Nat} (t i : Nat)
    (ha : ∀ j, i ≤ j → j < i+t → a j = b j) : diagonalCost a t i = diagonalCost b t i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    simp only [diagonalCost]
    rw [triangle_congr t i (fun j hj hk => ha j hj (by omega)),
        ih (i+1) (fun j hj hk => ha j (by omega) (by omega))]

theorem diagonal_bound (a : Nat → Nat) (t i : Nat) :
    a (i+t) ≤ d a t i + diagonalCost a t i := by
  induction t generalizing i with
  | zero => simp [d, diagonalCost]
  | succ t ih =>
    have h := ih (i+1)
    rw [show i+1+t=i+(t+1) by omega] at h
    simp only [d, diagonalCost, absDiff]
    omega

theorem not_gilbreath_of_endpoint (m : Nat)
    (H : 1 + diagonalCost h1 m 0 < h1 m) : ¬ GilbreathConjecture := by
  intro hg
  have hle := gilbreath_iff_boundary.mp hg m
  have hu := diagonal_bound h1 m 0
  simp only [Nat.zero_add] at hu
  change d h1 m 0 ≤ 1 at hle
  omega

/-- Delete the consecutive indices m through m+skip-1 from the prime enumeration. -/
def skipPrimes (m skip n : Nat) : Nat :=
  nthPrime (if n < m then n else n+skip)

theorem cofinite_prime_obstruction (m : Nat) :
    ∃ skip, 0 < skip ∧
      (∀ i, i < m → skipPrimes m skip i = nthPrime i) ∧
      (∀ i, m ≤ i → skipPrimes m skip i = nthPrime (i+skip)) ∧
      (∀ i, IsPrime (skipPrimes m skip i)) ∧
      (∀ i j, i < j → skipPrimes m skip i < skipPrimes m skip j) ∧
      1 < d (skipPrimes m skip) m 0 := by
  let skip := diagonalCost nthPrime m 0 + 1
  have agree : ∀ i, i < m → skipPrimes m skip i = nthPrime i := by
    intro i hi; simp [skipPrimes, hi]
  have tailEq : ∀ i, m ≤ i → skipPrimes m skip i = nthPrime (i+skip) := by
    intro i hi; simp [skipPrimes, show ¬i<m by omega]
  refine ⟨skip, by dsimp [skip]; omega, agree, tailEq,
    fun _ => nthPrime_prime _, ?_, ?_⟩
  · intro i j hij
    apply nthPrime_strict
    split <;> split <;> omega
  · have hc := diagonal_cost_congr (a := skipPrimes m skip) (b := nthPrime) m 0
      (fun j _ hj => agree j (by omega))
    have hb := diagonal_bound (skipPrimes m skip) m 0
    simp only [Nat.zero_add] at hb
    rw [tailEq m (by omega), hc] at hb
    have hn := nthPrime_lower (m+skip)
    dsimp [skip] at hn hb ⊢
    omega

/-- The anchor is 2,3. Its odd half-gaps ramp to w and stay there. -/
def ramp (w i : Nat) : Nat := if i = 0 then 1 else if i ≤ 3 then i else min (i-1) w

/-- Replace one constant-tail half-gap w by 3w. -/
def wheelFault (w m i : Nat) : Nat := if i=m then 3*w else ramp w i

theorem ramp_adjacent (w i : Nat) (hw : 3 ≤ w) :
    absDiff (ramp w i) (ramp w (i+1)) ≤ 1 := by
  simp only [ramp, absDiff]
  repeat' split
  all_goals omega

theorem ramp_flat (w i : Nat) (hw : 3 ≤ w) (hi : w+1 ≤ i) : ramp w i = w := by
  simp [ramp, show i ≠ 0 by omega, show ¬ i ≤ 3 by omega, Nat.min_eq_right (by omega : w ≤ i-1)]

theorem ramp_rows_binary (w s i : Nat) (hw : 3 ≤ w) : d (ramp w) (s+1) i ≤ 1 := by
  induction s generalizing i with
  | zero => exact ramp_adjacent w i hw
  | succ s ih =>
    have hl := ih i
    have hr := ih (i+1)
    change absDiff (d (ramp w) (s+1) i) (d (ramp w) (s+1) (i+1)) ≤ 1
    unfold absDiff
    omega

/-- On the leading diagonal, passing each site left of the flat tail costs at most one. -/
theorem wheelFault_leading (w m s i : Nat) (hw : 3 ≤ w) (hm : w+2 ≤ m)
    (hs : i+s+1=m) :
    2*w ≤ d (wheelFault w m) (s+1) i + (w+1-i) := by
  induction s generalizing i with
  | zero =>
    have hi : i+1=m := by omega
    change 2*w ≤ absDiff (wheelFault w m i) (wheelFault w m (i+1)) + _
    rw [show wheelFault w m i = w by
      simp [wheelFault, show i ≠ m by omega, ramp_flat w i hw (by omega)],
      show wheelFault w m (i+1) = 3*w by simp [wheelFault, hi], absDiff]
    omega
  | succ s ih =>
    have hr := ih (i+1) (by omega)
    have he := triangle_congr (a := wheelFault w m) (b := ramp w) (s+1) i
      (fun j _ hj => by simp [wheelFault, show j ≠ m by omega])
    change 2*w ≤ absDiff (d (wheelFault w m) (s+1) i)
      (d (wheelFault w m) (s+1) (i+1)) + _
    rw [he, absDiff]
    by_cases hi : w+1 ≤ i
    · have hz := constant_erosion (a := ramp w) s i w
        (fun j hj _ => ramp_flat w j hw (by omega))
      omega
    · have hb := ramp_rows_binary w s i hw
      omega

theorem wheelFault_first_failure (w L : Nat) (hw : 3 ≤ w) :
    let m := w+2+L
    (∀ k, 1 ≤ k → k ≤ m+1 → d (liftGap (wheelFault w m)) k 0 = 1) ∧
      2*(w-1)-1 ≤ d (liftGap (wheelFault w m)) (m+2) 0 := by
  dsimp only
  let m := w+2+L
  have good : ∀ s, s < m → d (wheelFault w m) s 0 ≤ 1 := by
    intro s hs
    rw [triangle_congr (b := ramp w) s 0 (fun j _ hj => by
      simp [wheelFault, show j ≠ m by omega])]
    cases s with
    | zero => simp [d, ramp]
    | succ t => exact ramp_rows_binary w t 0 hw
  have hz : 2*w ≤ d (wheelFault w m) m 0 + (w+1) := by
    simpa [show m-1+1=m by dsimp [m]; omega] using
      wheelFault_leading w m (m-1) 0 hw (by dsimp [m]; omega) (by dsimp [m]; omega)
  obtain ⟨ha,hb,_⟩ := first_bad_liftGap (wheelFault w m) m good (by omega)
  exact ⟨ha, by change 2*(w-1)-1 ≤ d (liftGap (wheelFault w m)) (m+2) 0; omega⟩

theorem wheelFault_gap_bounds (w m i : Nat) (hw : 3 ≤ w) :
    2 ≤ liftGap (wheelFault w m) (i+2) - liftGap (wheelFault w m) (i+1) ∧
    liftGap (wheelFault w m) (i+2) - liftGap (wheelFault w m) (i+1) ≤ 6*w := by
  change 2 ≤ _ + 2*wheelFault w m i - _ ∧ _ + 2*wheelFault w m i - _ ≤ 6*w
  simp only [Nat.add_sub_cancel_left, wheelFault, ramp]
  repeat' split
  all_goals omega

/-- Allow the four small prime exceptions. All later values pass the wheel sieve. -/
def Sifted (W n : Nat) : Prop :=
  n=2 ∨ n=3 ∨ n=5 ∨ n=7 ∨ Nat.gcd (n%W) W = 1

instance (W n : Nat) : Decidable (Sifted W n) := by unfold Sifted; infer_instance

theorem liftGap_prefix {g b : Nat → Nat} (n : Nat) (hg : ∀ j, j+2 ≤ n → g j = b j) :
    liftGap g n = liftGap b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      change liftGap g (n+1) + 2*g n = liftGap b (n+1) + 2*b n
      rw [ih (fun j hj => hg j (by omega)), hg n (by omega)]

theorem ramp_wheel_certificate (w : Nat) (hw : w=15 ∨ w=105) :
    (∀ n : Fin (w+3), Sifted (2*w) (liftGap (ramp w) n.val)) ∧
    Nat.gcd (liftGap (ramp w) (w+2) % (2*w)) (2*w) = 1 := by
  rcases hw with rfl | rfl <;> decide

theorem wheelFault_sifted (w L n : Nat) (hw : w=15 ∨ w=105) :
    Sifted (2*w) (liftGap (wheelFault w (w+2+L)) n) := by
  let m := w+2+L
  have h3 : 3 ≤ w := by omega
  have agree : ∀ j, j ≤ w+2 → liftGap (wheelFault w m) j = liftGap (ramp w) j :=
    fun j hj => liftGap_prefix j (fun i hi => by simp [wheelFault, show i ≠ m by dsimp [m]; omega])
  obtain ⟨cert,unit⟩ := ramp_wheel_certificate w hw
  by_cases hn : n ≤ w+2
  · change Sifted (2*w) (liftGap (wheelFault w m) n)
    rw [agree n hn]
    exact cert ⟨n, by omega⟩
  · have hm : ∀ k, liftGap (wheelFault w m) (w+2+k) % (2*w) =
        liftGap (ramp w) (w+2) % (2*w) := by
      intro k
      induction k with
      | zero => simp [agree]
      | succ k ih =>
        let i := w+1+k
        have hi : w+2+k = i+1 := by dsimp [i]; omega
        have hn' : w+2+(k+1) = i+2 := by dsimp [i]; omega
        rw [hn',liftGap]
        rw [hi] at ih
        by_cases he : i=m
        · rw [show wheelFault w m i = 3*w by simp [wheelFault, he],
              show 2*(3*w)=(2*w)*3 by omega, Nat.add_mul_mod_self_left, ih]
        · rw [show wheelFault w m i = w by simp [wheelFault, he, ramp_flat w i h3 (by dsimp [i]; omega)],
              Nat.add_mod_right, ih]
    refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
    change Nat.gcd (liftGap (wheelFault w m) n % (2*w)) (2*w) = 1
    rw [← show w+2+(n-(w+2))=n by omega, hm]
    exact unit

/-- The largest consecutive-unit gaps for the two certified wheels. -/
def wheelCap (W : Nat) : Nat := if W=30 then 6 else 10

def smallStep (W r : Nat) : Nat :=
  if Nat.gcd ((r+2)%W) W = 1 then 2 else
  if Nat.gcd ((r+4)%W) W = 1 then 4 else
  if Nat.gcd ((r+6)%W) W = 1 then 6 else
  if Nat.gcd ((r+8)%W) W = 1 then 8 else 10

set_option maxRecDepth 4096 in
theorem smallStep_certificate (W : Nat) (hw : W=30 ∨ W=210) :
    ∀ r : Fin W, Nat.gcd r.val W = 1 →
      0 < smallStep W r.val ∧ smallStep W r.val ≤ wheelCap W ∧
      Nat.gcd ((r.val + smallStep W r.val)%W) W = 1 := by
  rcases hw with rfl | rfl <;> decide

/-- Skip 5 and enumerate wheel units from 11 onward, starting with 2,3,7. -/
def compactWheel (W : Nat) : Nat → Nat
  | 0 => 2
  | 1 => 3
  | 2 => 7
  | 3 => 11
  | i+4 =>
    let prev := compactWheel W (i+3)
    prev + smallStep W (prev%W)

theorem compactWheel_units (W : Nat) (hw : W=30 ∨ W=210) (i : Nat) :
    Nat.gcd (compactWheel W (i+3)%W) W = 1 := by
  induction i with
  | zero => rcases hw with rfl | rfl <;> decide
  | succ i ih =>
    let n := compactWheel W (i+3)
    have cert := (smallStep_certificate W hw ⟨n%W, Nat.mod_lt _ (by omega)⟩ ih).2.2
    change Nat.gcd ((n + smallStep W (n%W))%W) W = 1
    simpa only [Nat.mod_add_mod] using cert

theorem compactWheel_obstruction (W : Nat) (hw : W=30 ∨ W=210) :
    (∀ n, Sifted W (compactWheel W n)) ∧
    (∀ n, compactWheel W n < compactWheel W (n+1) ∧
      compactWheel W (n+1)-compactWheel W n ≤ wheelCap W) ∧
    d (compactWheel W) 1 0 = 1 ∧ d (compactWheel W) 2 0 = 3 := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · intro n
    match n with
    | 0 => exact Or.inl rfl
    | 1 => exact Or.inr (Or.inl rfl)
    | 2 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | i+3 => exact Or.inr (Or.inr (Or.inr (Or.inr (compactWheel_units W hw i))))
  · intro n
    match n with
    | 0 | 1 | 2 => rcases hw with rfl | rfl <;> decide
    | i+3 =>
      let n := compactWheel W (i+3)
      have c := smallStep_certificate W hw ⟨n%W, Nat.mod_lt _ (by omega)⟩
        (compactWheel_units W hw i)
      change n < n+smallStep W (n%W) ∧ n+smallStep W (n%W)-n ≤ wheelCap W
      obtain ⟨hpos,hcap,_⟩ := c
      change 0 < smallStep W (n%W) at hpos
      change smallStep W (n%W) ≤ wheelCap W at hcap
      omega

set_option maxRecDepth 4096 in
theorem wheel_gap_hole (W : Nat) (hw : W=30 ∨ W=210) :
    ∀ j : Fin (W+wheelCap W+1), W+1 < j.val → ¬ Sifted W j.val := by
  rcases hw with rfl | rfl <;> decide

/-- Even permitting each small exceptional prime, every unbounded increasing wheel sequence
starting at 2 must cross an interval between units of length 6 or 10 respectively. -/
theorem wheel_cap_optimal (W : Nat) (hw : W=30 ∨ W=210) (f : Nat → Nat) (h0 : f 0=2)
    (inc : ∀ i, f i < f (i+1)) (sieve : ∀ n, Sifted W (f n)) :
    ∃ n, wheelCap W ≤ f (n+1) - f n := by
  have lower (n : Nat) : n ≤ f n := by
    induction n with
    | zero => omega
    | succ n ih => have := inc n; omega
  obtain ⟨j, hj, hjmin⟩ := least_nat_witness (P := fun j => W+1 < f j)
    ⟨W+2, by have := lower (W+2); omega⟩
  cases j with
  | zero => omega
  | succ i =>
    refine ⟨i, ?_⟩
    have hpre : f i ≤ W+1 := by
      by_cases hh : W+1 < f i
      · have := hjmin i hh; omega
      · omega
    by_cases hpost : f (i+1) < W+wheelCap W+1
    · exact False.elim (wheel_gap_hole W hw ⟨_, hpost⟩ hj (sieve (i+1)))
    · omega

/-- A finite change of one gap leaves the residue of every index modulo W unchanged. -/
def shiftedTail (W m jump n : Nat) : Nat :=
  if n<m then nthPrime n else nthPrime n + jump*W

theorem termwise_congruence_obstruction (W m : Nat) (hW : 0<W) :
    ∃ jump, (∀ n, n<m → shiftedTail W m jump n = nthPrime n) ∧
      (∀ n, shiftedTail W m jump n % W = nthPrime n % W) ∧
      (∀ n, m ≤ n → shiftedTail W m jump (n+1) - shiftedTail W m jump n =
        nthPrime (n+1) - nthPrime n) ∧
      (∀ n, shiftedTail W m jump n < shiftedTail W m jump (n+1)) ∧
      1 < d (shiftedTail W m jump) m 0 := by
  let jump := diagonalCost nthPrime m 0 + 2
  have agree : ∀ i, i < m → shiftedTail W m jump i = nthPrime i := by
    intro i hi; simp [shiftedTail, hi]
  refine ⟨jump, agree, ?_, ?_, ?_, ?_⟩
  · intro i; simp [shiftedTail]; split <;> simp
  · intro i hi; simp [shiftedTail, show ¬i<m by omega, show ¬i+1<m by omega]
    omega
  · intro i
    have hs := nthPrime_lt_succ i
    simp only [shiftedTail]; split <;> split <;> omega
  · have hc := diagonal_cost_congr (a := shiftedTail W m jump) (b := nthPrime) m 0
      (fun j _ hj => agree j (by omega))
    have hb := diagonal_bound (shiftedTail W m jump) m 0
    simp only [Nat.zero_add] at hb
    rw [show shiftedTail W m jump m = nthPrime m + jump*W by simp [shiftedTail], hc] at hb
    have hprod : jump ≤ jump*W := by
      simpa using Nat.mul_le_mul_left jump (show 1 ≤ W by omega)
    dsimp [jump] at hprod hb ⊢
    omega

/-- An entire infinite sequence with positive gaps 2 or 6 after the anchor 2,3,
and the first bad row at any prescribed depth of the form m+3. -/
theorem two_six_obstruction (m : Nat) :
    ∃ a : Nat → Nat, a 0 = 2 ∧ a 1 = 3 ∧
      (∀ i, a (i+2) = a (i+1)+2 ∨ a (i+2) = a (i+1)+6) ∧
      (∀ k, 1 ≤ k → k ≤ m+2 → d a k 0 = 1) ∧ d a (m+3) 0 = 3 := by
  let g := fun i : Nat => if i=m+1 then 3 else 1
  refine ⟨liftGap g, rfl, rfl, ?_, delayed_two_six_wave g m
    (fun j hj => by simp [g, show j ≠ m+1 by omega]) (by simp [g])⟩
  intro i
  change liftGap g (i+1)+2*g i = _ ∨ liftGap g (i+1)+2*g i = _
  by_cases hi : i=m+1 <;> simp [g, hi]

end Conjecture.Obstruction
