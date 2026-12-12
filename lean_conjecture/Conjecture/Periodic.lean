import Conjecture.Obstructions
import Conjecture.Edge

namespace Conjecture.Periodic

open Conjecture.Obstruction

/-- The two instances use wheels 30 (false) and 210 (true). -/
def wheel (b : Bool) : Nat := if b then 210 else 30
def period (b : Bool) : Nat := if b then 16 else 8
def lead (b : Bool) : Nat := if b then 3 else 2
def start (b : Bool) : Nat := if b then 33 else 14
def spike (b : Bool) : Nat := if b then 1 else 6
def cap (b : Bool) : Nat := if b then 9 else 6

def labels (b : Bool) : List Nat :=
  if b then [3, 5, 7, 11, 17, 23, 29, 31, 47, 61, 79, 89, 107, 121, 139, 157, 173, 191, 209]
  else [3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

def pulse (b : Bool) : List Nat :=
  if b then [1, 8, 7, 7, 6, 6, 5, 5, 4, 4, 4, 4, 4, 4, 4, 3, 2]
  else [6, 5, 4, 4, 4, 4, 3, 3, 2]

def rows (b : Bool) : List (List Nat) :=
  if b then [
    [1, 1, 2, 3, 3, 3, 1, 8, 7, 9, 5, 9, 7, 9, 9, 8, 9, 9, 6],
    [0, 1, 1, 0, 0, 2, 7, 1, 2, 4, 4, 2, 2, 0, 1, 1, 0, 3, 3],
    [1, 0, 1, 0, 2, 5, 6, 1, 2, 0, 2, 0, 2, 1, 0, 1, 3, 0, 3],
    [1, 1, 1, 2, 3, 1, 5, 1, 2, 2, 2, 2, 1, 1, 1, 2, 3, 3, 3],
    [0, 0, 1, 1, 2, 4, 4, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1],
    [0, 1, 0, 1, 2, 0, 3, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0],
    [1, 1, 1, 1, 2, 3, 2, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1],
    [0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1],
    [0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1],
    [1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1],
    [1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1],
    [0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1],
    [0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1],
    [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1],
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
  else [
    [1, 1, 2, 1, 2, 1, 2, 3, 1, 3],
    [0, 1, 1, 1, 1, 1, 1, 2, 2, 1],
    [1, 0, 0, 0, 0, 0, 1, 0, 1, 0],
    [1, 0, 0, 0, 0, 1, 1, 1, 1, 0],
    [1, 0, 0, 0, 1, 0, 0, 0, 1, 0],
    [1, 0, 0, 1, 1, 0, 0, 1, 1, 0],
    [1, 0, 1, 0, 1, 0, 1, 0, 1, 0],
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

def state (b : Bool) (i : Nat) : Nat :=
  if i < lead b then i else lead b + (i-lead b) % period b

def launch (b : Bool) (k : Nat) : Nat := start b + period b*k
def cell (b : Bool) (t i : Nat) : Nat := ((rows b)[t]!)[i]!
def normal (b : Bool) (i : Nat) : Nat := cell b 0 (state b i)

/-- A finite, checked transition table includes every transient and every
periodic column. The last piece certifies the changed rightmost diagonal. -/
theorem row_certificate (b : Bool) :
    (∀ t : Fin (period b), ∀ i : Fin (lead b + period b),
      cell b (t.val+1) i = absDiff (cell b t i) (cell b t (state b (i.val+1)))) ∧
    (∀ t : Fin (period b), cell b t 0 ≤ 1) ∧
    (∀ i : Fin (lead b + period b), cell b (period b) i = 0) ∧
    (pulse b)[0]! = spike b ∧ (pulse b)[period b]! = 2 ∧
    (∀ t : Fin (period b), (pulse b)[t.val+1]! =
      absDiff (cell b t (state b (start b - t.val - 1))) (pulse b)[t.val]!) := by
  cases b <;> decide

theorem state_bound (b : Bool) (i : Nat) : state b i < lead b + period b := by
  cases b <;> simp [state, lead, period] <;> split <;> omega

theorem state_step (b : Bool) (i : Nat) : state b (i+1) = state b (state b i + 1) := by
  cases b <;> simp only [state, lead, period, Bool.false_eq_true, ↓reduceIte]
  all_goals repeat' split
  all_goals omega

theorem state_launch_diag (b : Bool) (k t : Nat) (ht : t ≤ period b) :
    state b (launch b k - t) = state b (start b - t) := by
  cases b <;> simp [state, launch, lead, period, start] at *
  all_goals repeat' split
  all_goals omega

theorem row_table_exact (b : Bool) (t i : Nat) (ht : t ≤ period b) :
    d (normal b) t i = cell b t (state b i) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    have cert := (row_certificate b).1 ⟨t, by omega⟩ ⟨state b i, state_bound b i⟩
    change absDiff (d (normal b) t i) (d (normal b) t (i+1)) = _
    rw [ih i (by omega), ih (i+1) (by omega), state_step b i]
    exact cert.symm

theorem row_extinct (b : Bool) (u i : Nat) :
    d (normal b) (period b+u) i = 0 := by
  induction u generalizing i with
  | zero =>
    exact (row_table_exact b (period b) i (Nat.le_refl _)).trans
      ((row_certificate b).2.2.1 ⟨_, state_bound b i⟩)
  | succ u ih =>
    change absDiff (d (normal b) (period b+u) i) (d (normal b) (period b+u) (i+1)) = 0
    rw [ih, ih]; decide

theorem baseline_safe (b : Bool) (s : Nat) : d (normal b) s 0 ≤ 1 := by
  by_cases hs : s < period b
  · rw [row_table_exact b _ _ (by omega), show state b 0 = 0 by cases b <;> decide]
    exact (row_certificate b).2.1 ⟨s,hs⟩
  · rw [show s = period b+(s-period b) by omega, row_extinct]
    decide

theorem launch_large (b : Bool) (k : Nat) : period b ≤ launch b k := by
  cases b <;> simp [period, start, launch] <;> omega

theorem launch_wave (b : Bool) (k : Nat) (f : Nat → Nat)
    (before : ∀ i, i < launch b k → f i = normal b i)
    (hs : f (launch b k) = spike b) :
    (∀ n, 1 ≤ n → n ≤ launch b k + 1 → d (liftGap f) n 0 = 1) ∧
    d (liftGap f) (launch b k + 2) 0 = 3 := by
  let m := launch b k
  have hm : period b ≤ m := launch_large b k
  have side (t i : Nat) (hi : i+t < m) : d f t i = d (normal b) t i :=
    triangle_congr t i (fun j _ hj => before j (by omega))
  have pre : ∀ t, t < m → d f t 0 ≤ 1 :=
    fun t ht => (side t 0 (by omega)) ▸ baseline_safe b t
  have leadPulse (t : Nat) (ht : t ≤ period b) : d f t (m-t) = (pulse b)[t]! := by
    induction t with
    | zero => simpa [m,d] using hs.trans (row_certificate b).2.2.2.1.symm
    | succ t ih =>
      change absDiff (d f t (m-(t+1))) (d f t (m-(t+1)+1)) = _
      rw [show m-(t+1)+1 = m-t by omega, ih (by omega), side _ _ (by omega),
        row_table_exact b _ _ (by omega), show m-(t+1)=launch b k-(t+1) by rfl,
        state_launch_diag b k (t+1) ht]
      exact ((row_certificate b).2.2.2.2.2 ⟨t, by omega⟩).symm
  have survives (u : Nat) (hu : period b+u ≤ m) :
      d f (period b+u) (m-(period b+u)) = 2 := by
    induction u with
    | zero => exact (leadPulse _ (by omega)).trans (row_certificate b).2.2.2.2.1
    | succ u ih =>
      let t := period b + u
      change absDiff (d f t (m-(t+1))) (d f t (m-(t+1)+1)) = 2
      have ht : t+1 ≤ m := hu
      rw [show m-(t+1)+1 = m-t by omega, ih (by omega), side _ _ (by omega),
        row_extinct b u]
      decide
  have apex := survives (m-period b) (by omega)
  rw [show period b+(m-period b)=m by omega, Nat.sub_self] at apex
  obtain ⟨good,eqn,_⟩ := first_bad_liftGap f m pre (by omega)
  exact ⟨good, by simpa [apex] using eqn⟩


/-- First positive half-step, up to five, reaching a wheel unit. -/
def nextHalf (b : Bool) (r : Nat) : Nat :=
  1 + ((List.range 5).find? (fun j => Nat.gcd ((r+2*(1+j)) % wheel b) (wheel b) == 1)).getD 0

def residue (b : Bool) (q : Nat) : Nat := (labels b)[q]! % wheel b

set_option maxRecDepth 8192 in
theorem wheel_certificate (b : Bool) :
    (∀ i : Fin (lead b+period b),
      1 ≤ cell b 0 i ∧ cell b 0 i ≤ cap b ∧
      residue b (state b (i.val+1)) = (residue b i + 2*cell b 0 i) % wheel b ∧
      (lead b ≤ i.val → Nat.gcd (residue b i) (wheel b) = 1)) ∧
    Nat.gcd ((residue b (state b (start b)) + 2*spike b) % wheel b) (wheel b) = 1 ∧
    (∀ r : Fin (wheel b), Nat.gcd r.val (wheel b) = 1 →
      Nat.gcd ((r.val + 2*nextHalf b r) % wheel b) (wheel b) = 1) ∧
    (∀ r : Fin (wheel b), 1 ≤ nextHalf b r ∧ nextHalf b r ≤ cap b) ∧
    1 ≤ spike b ∧ spike b ≤ cap b := by
  cases b <;> decide

def halfStep (b : Bool) (k i r : Nat) : Nat :=
  if i < launch b k then normal b i else if i = launch b k then spike b else nextHalf b r

def oddPoint (b : Bool) (k : Nat) : Nat → Nat
  | 0 => 3
  | i+1 => oddPoint b k i + 2*halfStep b k i (oddPoint b k i % wheel b)

def perturbed (b : Bool) (k i : Nat) : Nat := halfStep b k i (oddPoint b k i % wheel b)

theorem wheel_positive (b : Bool) : 0 < wheel b := by cases b <;> decide

theorem before_residue (b : Bool) (k i : Nat) (hi : i ≤ launch b k) :
    oddPoint b k i % wheel b = residue b (state b i) := by
  induction i with
  | zero => change 3 % wheel b = residue b (state b 0); cases b <;> decide
  | succ i ih =>
    change (oddPoint b k i + 2*halfStep b k i _) % wheel b = _
    rw [halfStep, ite_eq_left (by omega), ← Nat.mod_add_mod, ih (by omega), state_step b i]
    exact ((wheel_certificate b).1 ⟨_,state_bound b i⟩).2.2.1.symm

theorem point_unit (b : Bool) (k i : Nat) (hi : lead b ≤ i) :
    Nat.gcd (oddPoint b k i % wheel b) (wheel b) = 1 := by
  induction i with
  | zero => cases b <;> simp [lead] at hi
  | succ i ih =>
    by_cases hlt : i+1 ≤ launch b k
    · rw [before_residue _ _ _ hlt]
      have hlead : lead b ≤ state b (i+1) := by simp [state, Nat.not_lt_of_ge hi]
      exact ((wheel_certificate b).1 ⟨_, state_bound b (i+1)⟩).2.2.2 hlead
    · change Nat.gcd ((oddPoint b k i + 2*halfStep b k i _) % wheel b) _ = 1
      rw [← Nat.mod_add_mod, halfStep, ite_eq_right (by omega)]
      by_cases he : i=launch b k
      · subst i
        rw [ite_eq_left rfl, before_residue _ _ _ (Nat.le_refl _)]
        have he := state_launch_diag b k 0 (Nat.zero_le _)
        simp only [Nat.sub_zero] at he
        rw [he]
        exact (wheel_certificate b).2.1
      · rw [ite_eq_right he]
        have hl : lead b ≤ launch b k := by cases b <;> simp [lead,launch,start,period] <;> omega
        exact (wheel_certificate b).2.2.1
          ⟨_,Nat.mod_lt _ (wheel_positive b)⟩ (ih (by omega))

theorem point_sifted (b : Bool) (k i : Nat) : Sifted (wheel b) (oddPoint b k i) := by
  by_cases hlead : lead b ≤ i
  · exact Or.inr (Or.inr (Or.inr (Or.inr (point_unit b k i hlead))))
  · have hi : i=0 ∨ i=1 ∨ i=2 := by cases b <;> simp [lead] at hlead <;> omega
    have hm : 2 < launch b k := by cases b <;> simp [launch,period,start] <;> omega
    rcases hi with rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · refine Or.inr (Or.inr (Or.inl ?_))
      change 3 + 2 * halfStep b k 0 _ = 5
      rw [halfStep, ite_eq_left (by omega)]
      cases b <;> decide
    · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
      change 3 + 2 * halfStep b k 0 _ + 2 * halfStep b k 1 _ = 7
      simp only [halfStep, ite_eq_left (show 0 < launch b k by omega), ite_eq_left (show 1 < launch b k by omega)]
      cases b <;> decide

theorem perturbed_bound (b : Bool) (k i : Nat) :
    1 ≤ perturbed b k i ∧ perturbed b k i ≤ cap b := by
  unfold perturbed halfStep
  split
  · exact ⟨((wheel_certificate b).1 ⟨_,state_bound b i⟩).1,
      ((wheel_certificate b).1 ⟨_,state_bound b i⟩).2.1⟩
  · split
    · exact (wheel_certificate b).2.2.2.2
    · exact (wheel_certificate b).2.2.2.1 ⟨_,Nat.mod_lt _ (wheel_positive b)⟩

theorem perturbed_oddPoint (b : Bool) (k i : Nat) :
    liftGap (perturbed b k) (i+1) = oddPoint b k i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change liftGap (perturbed b k) (i+1) + _ = _
    rw [ih]
    rfl

/-- For the two wheels the uniform ordinary gap caps are 12 and 18. The first
bad full row is respectively 16+8k and 35+16k. -/
theorem delayed_periodic_wheel (b : Bool) (k : Nat) :
    ∃ a : Nat → Nat, a 0 = 2 ∧ a 1 = 3 ∧
      (∀ i, Sifted (wheel b) (a i)) ∧
      (∀ i, a i < a (i+1) ∧ a (i+1)-a i ≤ 2*cap b) ∧
      (∀ n, 1 ≤ n → n ≤ launch b k + 1 → d a n 0 = 1) ∧
      d a (launch b k + 2) 0 = 3 := by
  refine ⟨liftGap (perturbed b k), rfl, rfl, ?_, ?_, ?_⟩
  · intro i
    cases i with
    | zero => exact Or.inl rfl
    | succ i => rw [perturbed_oddPoint]; exact point_sifted b k i
  · intro i
    cases i with
    | zero => change 2 < 3 ∧ 3-2 ≤ 2*cap b; cases b <;> decide
    | succ i =>
      have := perturbed_bound b k i
      change _ < liftGap (perturbed b k) (i+1) + 2*perturbed b k i ∧
        liftGap (perturbed b k) (i+1) + 2*perturbed b k i - _ ≤ _
      omega
  · exact launch_wave b k _ (fun i hi => by simp [perturbed, halfStep, hi])
      (by simp [perturbed, halfStep])


/-- All words of a given length with half-gaps at most four, starting at
residue r and visiting units modulo 30 after every step. -/
def wheelWords : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | t+1, r => (List.range 4).flatMap fun j =>
    let next := (r+2*(j+1))%30
    if Nat.gcd next 30 = 1 then (wheelWords t next).map ((j+1) :: ·) else []

def window (g : Nat → Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | t+1, i => g i :: window g t (i+1)

theorem window_get (g : Nat → Nat) (t i j : Nat) (hj : j < t) :
    (window g t i)[j]! = g (i+j) := by
  induction t generalizing i j with
  | zero => omega
  | succ t ih =>
    cases j with
    | zero => simp [window]
    | succ j =>
      simp only [window, List.getElem!_cons_succ, ih (i+1) j (by omega)]
      congr 1
      omega

theorem window_sifted_mem (g P : Nat → Nat) (i t : Nat)
    (bounded : ∀ j, 1 ≤ g j ∧ g j ≤ 4)
    (step : ∀ j, P (j+1) = P j + 2*g j)
    (units : ∀ j, i < j → Nat.gcd (P j % 30) 30 = 1) :
    window g t i ∈ wheelWords t (P i % 30) := by
  induction t generalizing i with
  | zero => simp [wheelWords, window]
  | succ t ih =>
    apply List.mem_flatMap.mpr
    let j := g i - 1
    have hg := bounded i
    have he : j+1 = g i := by dsimp [j]; omega
    refine ⟨j,List.mem_range.mpr (by dsimp [j]; omega),?_⟩
    have hu := units (i+1) (by omega)
    have hn : (P i % 30 + 2*g i)%30 = P (i+1)%30 := by rw [Nat.mod_add_mod, step]
    simp only [he,hn,hu,↓reduceIte]
    exact List.mem_map.mpr ⟨_,ih (i+1) (fun j hj => units j (by omega)),rfl⟩

-- Exhausts every permitted nine-gap cone.
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem short_wheel_certificate :
    ∀ r : Fin 30, r.val = 5 ∨ Nat.gcd r.val 30 = 1 →
    (wheelWords 9 r).all (fun w => decide (d (fun i => w[i]!) 8 0 ≤ 1)) = true := by
  decide

theorem narrow_wheel_eight (g : Nat → Nat) (bounded : ∀ j, 1 ≤ g j ∧ g j ≤ 4)
    (sift : ∀ n, Sifted 30 (liftGap g n)) (i : Nat) (hi : 1 ≤ i) : d g 8 i ≤ 1 := by
  let P := fun n => liftGap g (n+1)
  have step (j) : P (j+1) = P j + 2*g j := rfl
  have lb (j : Nat) : 3+2*j ≤ P j := by
    induction j with
    | zero => exact Nat.le_refl 3
    | succ t ih => rw [step]; have := bounded t; omega
  have unitOr (j : Nat) (hj : 1 ≤ j) : P j = 5 ∨ Nat.gcd (P j % 30) 30 = 1 := by
    have hp := sift (j+1)
    change P j=2 ∨ P j=3 ∨ P j=5 ∨ P j=7 ∨ Nat.gcd (P j%30) 30=1 at hp
    have h := lb j
    rcases hp with h|h|h|h|h
    · omega
    · omega
    · exact Or.inl h
    · exact Or.inr (by rw [h]; decide)
    · exact Or.inr h
  have mem := window_sifted_mem g P i 9 bounded step (by
    intro j hj
    have h := lb j
    rcases unitOr j (by omega) with hh|hh
    · omega
    · exact hh)
  have elig : P i % 30 = 5 ∨ Nat.gcd (P i % 30) 30 = 1 := by
    rcases unitOr i hi with he|he
    · left; rw [he]
    · exact Or.inr he
  have flag := List.all_eq_true.mp (short_wheel_certificate ⟨_,by omega⟩ elig) _ mem
  have cert := of_decide_eq_true flag
  have shift (s n : Nat) : d (fun j => g (i+j)) s n = d g s (i+n) := by
    induction s generalizing n with
    | zero => rfl
    | succ s ih => change absDiff _ _ = absDiff _ _; rw [ih n, ih (n+1), Nat.add_assoc]
  have he := triangle_congr (a := fun j => (window g 9 i)[j]!) (b := fun j => g (i+j)) 8 0
    (fun j _ hj => window_get g 9 i j (by omega))
  rw [he, shift, Nat.add_zero] at cert
  exact cert

theorem cap_eight_no_delayed_failure (g : Nat → Nat)
    (bounded : ∀ j, 1 ≤ g j ∧ g j ≤ 4) (sift : ∀ n, Sifted 30 (liftGap g n))
    (prefixOK : ∀ k, 1 ≤ k → k ≤ 10 → d (liftGap g) k 0 = 1) :
    ∀ k, 1 ≤ k → d (liftGap g) k 0 = 1 := by
  have early (s : Nat) (hs : s ≤ 8) : d g s 0 ≤ 1 := by
    have a := prefixOK (s+2) (by omega) (by omega)
    rw [liftGap_left_step, prefixOK (s+1) (by omega) (by omega), absDiff] at a
    omega
  have later (t i : Nat) : d g (8+t) i ≤ 1 := by
    induction t generalizing i with
    | zero =>
      cases i with
      | zero => exact early 8 (by decide)
      | succ i => exact narrow_wheel_eight g bounded sift (i+1) (by omega)
    | succ t ih =>
      change absDiff (d g (8+t) i) (d g (8+t) (i+1)) ≤ 1
      have := ih i; have := ih (i+1); unfold absDiff; omega
  intro k hk
  cases k with
  | zero => omega
  | succ k =>
    apply liftGap_good_prefix
    intro s _
    by_cases hs : s ≤ 8
    · exact early s hs
    · simpa [show 8+(s-8)=s by omega] using later (s-8) 0


/-- Drop three entries of the ordinary 30-wheel walk at alternate positions. -/
def cut30 (k : Nat) : Nat := 13+8*k
def retained (k i : Nat) : Nat := i + min (i-cut30 k) 3
def sharpGap (k i : Nat) : Nat :=
  let j := retained k i
  if cut30 k ≤ i ∧ i < cut30 k + 3 then normal false j + normal false (j+1)
  else normal false j

theorem retained_lift (k i : Nat) :
    liftGap (sharpGap k) (i+1) = liftGap (normal false) (retained k i+1) := by
  induction i with
  | zero => rw [show retained k 0=0 by simp [retained]]; rfl
  | succ i ih =>
    change liftGap (sharpGap k) (i+1) + 2*sharpGap k i = _
    rw [ih]
    by_cases hc : cut30 k ≤ i ∧ i < cut30 k + 3
    · have he : retained k (i+1) = retained k i+2 := by unfold retained; omega
      rw [he, sharpGap, ite_eq_left hc]
      change _ = _ + 2*normal false (retained k i) + 2*normal false (retained k i+1)
      omega
    · have he : retained k (i+1) = retained k i+1 := by unfold retained; omega
      rw [he, sharpGap, ite_eq_right hc]
      rfl

theorem normal_sifted (b : Bool) (i : Nat) : Sifted (wheel b) (liftGap (normal b) (i+1)) := by
  have hlt : i < launch b i := by cases b <;> simp [launch, start, period] <;> omega
  have he := liftGap_prefix (g := normal b) (b := perturbed b i) (i+1)
    (fun t ht => by simp [perturbed,halfStep,show t < launch b i by omega])
  rw [he, perturbed_oddPoint]
  exact point_sifted b i i

theorem sharp_before (k i : Nat) (hi : i < cut30 k) : sharpGap k i = normal false i := by
  simp [sharpGap,retained, show ¬ cut30 k ≤ i by omega, show i-cut30 k=0 by omega]

theorem sharp_shift (k n : Nat) (hn : 2 ≤ n) : sharpGap k (n+8*k) = sharpGap 0 n := by
  have state_eq (j : Nat) (hj : 2 ≤ j) : state false (j+8*k) = state false j := by
    simp only [state,lead,period,Bool.false_eq_true,↓reduceIte]
    repeat' split
    all_goals omega
  have ret : retained k (n+8*k) = retained 0 n + 8*k := by unfold retained cut30; omega
  have h2 : 2 ≤ retained 0 n := by unfold retained; omega
  have hc : (cut30 k ≤ n+8*k ∧ n+8*k < cut30 k+3) ↔ (cut30 0 ≤ n ∧ n < cut30 0+3) := by
    unfold cut30; omega
  simp only [sharpGap,ret,hc,normal,state_eq _ h2,show retained 0 n+8*k+1 =
    retained 0 n+1+8*k by omega, state_eq _ (show 2 ≤ retained 0 n+1 by omega)]

theorem sharp_bounds (k i : Nat) : 1 ≤ sharpGap k i ∧ sharpGap k i ≤ 5 := by
  by_cases hc : cut30 k ≤ i ∧ i < cut30 k + 3
  · let n := i-8*k
    have hn : 13 ≤ n ∧ n ≤ 15 := by dsimp [n]; unfold cut30 at hc; omega
    rw [show i=n+8*k by dsimp [n]; omega, sharp_shift _ _ (by omega)]
    have he : n=13 ∨ n=14 ∨ n=15 := by omega
    rcases he with he|he|he <;> rw [he] <;> decide
  · simp only [sharpGap,ite_eq_right hc,normal]
    have cert : ∀ j : Fin 10, 1 ≤ cell false 0 j ∧ cell false 0 j ≤ 5 := by decide
    exact cert ⟨_,state_bound false _⟩

theorem short_splice_certificate : ∀ u : Fin 4,
    d (sharpGap 0) 8 (5+u.val) = (if u.val=3 then 2 else 0) := by decide

theorem shift_row (a : Nat → Nat) (p t i : Nat) :
    d (fun j => a (j+p)) t i = d a t (i+p) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    change absDiff _ _ = absDiff _ _
    rw [ih i,ih (i+1),show i+1+p=i+p+1 by omega]

theorem sharp_front (k i : Nat) (hi : i ≤ 8+8*k) :
    d (sharpGap k) 8 i = (if i=8+8*k then 2 else 0) := by
  by_cases ha : i+8 < cut30 k
  · rw [triangle_congr (b := normal false) 8 i (fun j _ hj => sharp_before _ _ (by omega))]
    have he : i≠8+8*k := by unfold cut30 at ha; omega
    simpa [he,period] using row_extinct false 0 i
  · let u := i-(5+8*k)
    have hu : u < 4 := by dsimp [u]; unfold cut30 at ha; omega
    have hi' : i = 5+u+8*k := by dsimp [u]; unfold cut30 at ha; omega
    rw [hi', ← shift_row (sharpGap k) (8*k) 8 (5+u),
      triangle_congr (b := sharpGap 0) 8 (5+u) (fun j hj _ => sharp_shift _ _ (by omega))]
    have flag := short_splice_certificate ⟨u,hu⟩
    change d (sharpGap 0) 8 (5+u) = if u=3 then 2 else 0 at flag
    rw [flag]
    split <;> split <;> omega

theorem zero_front_read (a : Nat → Nat) (n s : Nat)
    (H : ∀ j, j ≤ n → a j = if j=n then 2 else 0) (hs : s ≤ n) :
    d a s 0 = if s=n then 2 else 0 := by
  cases s with
  | zero => exact H 0 hs
  | succ s =>
    rw [constant_prefix_edge (a := a) s 0 0 (fun j _ hj => by
      rw [H j (by omega),ite_eq_right (by omega)]),Nat.zero_add, H (s+1) hs]
    simp [absDiff]

theorem sharp_delayed_wheel30 (k : Nat) :
    ∃ a : Nat → Nat, a 0=2 ∧ a 1=3 ∧ (∀ i, Sifted 30 (a i)) ∧
      (∀ i, a i < a (i+1) ∧ a (i+1)-a i ≤ 10) ∧
      (∀ n, 1 ≤ n → n ≤ 17+8*k → d a n 0 = 1) ∧ d a (18+8*k) 0 = 3 := by
  let f := sharpGap k
  let stop := 8+8*k
  have front (s : Nat) (hs : s ≤ stop) : d f (8+s) 0 = (if s=stop then 2 else 0) := by
    rw [d_restart f 8 s 0]
    exact zero_front_read (d f 8) stop s (sharp_front k) hs
  have pre : ∀ s, s < 8+stop → d f s 0 ≤ 1 := by
    intro s hs
    by_cases h8 : s < 8
    · rw [triangle_congr (a := f) (b := normal false) s 0 (fun j _ hj => sharp_before _ _ (by unfold cut30; omega))]
      exact baseline_safe false s
    · have h := front (s-8) (by omega)
      rw [show 8+(s-8)=s by omega, ite_eq_right (by omega)] at h
      omega
  have bad := front stop (Nat.le_refl _)
  rw [ite_eq_left rfl] at bad
  obtain ⟨ok,eqn,_⟩ := first_bad_liftGap f (8+stop) pre (by omega)
  refine ⟨liftGap f,rfl,rfl,?_,?_,?_,?_⟩
  · intro i; cases i with
    | zero => exact Or.inl rfl
    | succ i => rw [show liftGap f (i+1)=_ from retained_lift k i]; exact normal_sifted false _
  · intro i; cases i with
    | zero => change 2<3 ∧ 3-2 ≤ 10; decide
    | succ i =>
      have h := sharp_bounds k i
      change _ < liftGap f (i+1) + 2*sharpGap k i ∧ liftGap f (i+1)+2*sharpGap k i - _ ≤ 10
      omega
  · exact fun n hn hN => ok n hn (by dsimp [stop]; omega)
  · rw [show 18+8*k=8+stop+2 by dsimp [stop]; omega,eqn,bad]

end Conjecture.Periodic
