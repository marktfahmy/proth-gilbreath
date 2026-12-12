import Conjecture.Periodic

namespace Conjecture.Wheel210

open Obstruction

/-- Spatial period 32 after four initial columns and temporal period four after
32 iterations. The finite transition checks below validate all table entries. -/
def table : List (List Nat) := [
  [1, 1, 2, 3, 1, 2, 3, 4, 3, 2, 3, 4, 5, 4, 5, 4, 3, 2, 3, 4, 5, 4, 5, 4, 5, 1, 5, 4, 3, 2, 1, 5, 1, 5, 1, 2],
  [0, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 4, 1, 1, 1, 1, 4, 4, 4, 4, 1, 1],
  [1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0],
  [1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 0, 0, 3, 3, 0, 0, 3, 3, 0, 0],
  [0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 0],
  [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0],
  [1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0],
  [1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0],
  [0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0],
  [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 0, 0],
  [1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0],
  [1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 0, 0, 3, 3, 3, 3, 0, 0, 0, 0, 3, 3, 0, 0, 3, 3, 0, 0],
  [0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 3, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 3, 0, 3, 0, 3, 0, 0],
  [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 3, 3, 3, 3, 0, 0, 3, 3, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0],
  [1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 3, 0, 0, 0, 3, 0, 3, 0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0],
  [1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 3, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0],
  [0, 1, 1, 1, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0],
  [1, 0, 0, 1, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 3, 3, 3, 3, 0, 0],
  [1, 0, 1, 1, 0, 0, 0, 3, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0],
  [1, 1, 0, 1, 0, 0, 3, 3, 3, 3, 0, 0, 3, 3, 0, 0, 3, 3, 0, 0, 0, 0, 3, 3, 3, 3, 0, 0, 3, 3, 0, 0, 3, 3, 0, 0],
  [0, 1, 1, 1, 0, 3, 0, 0, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 0],
  [1, 0, 0, 1, 3, 3, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0, 3, 3, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0],
  [1, 0, 1, 2, 0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3],
  [1, 1, 1, 2, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3],
  [0, 0, 1, 1, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0],
  [0, 1, 0, 1, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0],
  [1, 1, 1, 1, 0, 3, 0, 3, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 0, 0],
  [0, 0, 0, 1, 3, 3, 3, 3, 0, 0, 0, 0, 3, 3, 3, 3, 0, 0, 0, 0, 3, 3, 3, 3, 0, 0, 0, 0, 3, 3, 3, 3, 0, 0, 0, 0],
  [0, 0, 1, 2, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3],
  [0, 1, 1, 2, 0, 0, 3, 3, 0, 0, 3, 3, 0, 0, 3, 3, 0, 0, 3, 3, 0, 0, 3, 3, 0, 0, 3, 3, 0, 0, 3, 3, 0, 0, 3, 3],
  [1, 0, 1, 2, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3],
  [1, 1, 1, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

def labels : List Nat := [3, 5, 7, 11, 17, 19, 23, 29, 37, 43, 47, 53, 61, 71, 79, 89, 97, 103, 107, 113, 121, 131, 139, 149, 157, 167, 169, 179, 187, 193, 197, 199, 209, 211, 221, 223]

def earlySignal : List Nat := [2, 1, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 3, 3, 0, 3, 3, 3, 0]

def col (i : Nat) := if i < 4 then i else 4+(i-4)%32
def time (t : Nat) := if t < 32 then t else 32+(t-32)%4
def cell (t i : Nat) : Nat := (table[t]!)[i]!
def base (i : Nat) : Nat := cell 0 (col i)
def launch (k : Nat) := 58+32*k
def altered (k i : Nat) : Nat :=
  if i < launch k then base i else if i = launch k then 2
  else if i = launch k + 1 then 3 else base (i-1)

def signal (k t : Nat) : Nat :=
  if t < 32 then earlySignal[t]! else if t+4 ≤ launch k then 3 else 2

theorem phase_steps (i : Nat) :
    col i < 36 ∧ time i < 36 ∧
    col (i+1) = col (col i+1) ∧ time (i+1) = time (time i+1) := by
  unfold col time
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals repeat' split
  all_goals omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem background (t i : Nat) : d base t i = cell (time t) (col i) := by
  have transition : ∀ s j : Fin 36, cell (time (s.val+1)) j =
      absDiff (cell s j) (cell s (col (j.val+1))) := by decide
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    change absDiff (d base t i) (d base t (i+1)) = _
    rw [ih, ih, (phase_steps i).2.2.1, (phase_steps t).2.2.2]
    exact (transition ⟨_,(phase_steps t).2.1⟩ ⟨_,(phase_steps i).1⟩).symm

set_option maxRecDepth 8192 in
/-- A replacement at column 58 + 32k reaches column zero with value two.
After the initial 32 folds it has value three and crosses the extinct periodic
tail. The final four folds through the nonextinct transient are included. -/
theorem pulse_arrival (k : Nat) :
    (∀ s, s < launch k → d (altered k) s 0 ≤ 1) ∧
      d (altered k) (launch k) 0 = 2 := by
  have leftOK : ∀ t : Fin 36, cell t 0 ≤ 1 := by decide
  have front : ∀ t, t < launch k → signal k (t+1) =
      absDiff (cell (time t) (col (launch k-t-1))) (signal k t) := by
    intro t ht
    by_cases early : t < 32
    · have cert : ∀ u : Fin 32, signal 0 (u.val+1) =
          absDiff (cell (time u) (col (launch 0-u.val-1))) (signal 0 u) := by decide
      have pos : col (launch k-t-1) = col (launch 0-t-1) := by
        unfold col launch
        repeat' split
        all_goals omega
      have agree (u : Nat) (hu : u ≤ 32) : signal k u = signal 0 u := by
        unfold signal launch
        repeat' split
        all_goals omega
      rw [pos, agree t (by omega), agree (t+1) (by omega)]
      exact cert ⟨_,early⟩
    · by_cases far : 4 ≤ launch k-t-1
      · have zero : ∀ t j : Fin 36, 32 ≤ t.val → 4 ≤ j.val → cell t j = 0 := by decide
        have := zero ⟨_,(phase_steps t).2.1⟩ ⟨_,(phase_steps _).1⟩
          (by change 32 ≤ time t; unfold time; split <;> omega)
          (by change 4 ≤ col _; unfold col; split <;> omega)
        dsimp only at this
        rw [this]
        simp [signal, show ¬t+1<32 by omega, early, show t+1+4 ≤ launch k by omega,
          show t+4 ≤ launch k by omega, absDiff]
      · let j := launch k-t-1
        have hj : j < 4 := by dsimp [j]; omega
        have htime : time t = time (launch 0-j-1) := by
          have hv : ¬launch 0-j-1 < 32 := by dsimp [launch]; omega
          simp only [time, ite_eq_right early, ite_eq_right hv]
          dsimp [j,launch] at *
          omega
        have agree (u v : Nat) (hu : 32 ≤ u) (hv : 32 ≤ v)
            (he : u + 58 = v + launch k) : signal k u = signal 0 v := by
          unfold signal launch at *
          repeat' split
          all_goals omega
        have cert : ∀ q : Fin 4, signal 0 (launch 0-q.val) =
            absDiff (cell (time (launch 0-q.val-1)) (col q)) (signal 0 (launch 0-q.val-1)) := by decide
        change signal k (t+1) = absDiff (cell (time t) (col j)) (signal k t)
        rw [htime, agree (t+1) (launch 0-j) (by omega) (by unfold launch; omega)
              (by dsimp [j,launch] at *; omega),
          agree t (launch 0-j-1) (by omega) (by unfold launch; omega)
              (by dsimp [j,launch] at *; omega)]
        exact cert ⟨j,hj⟩
  have arrival (s i : Nat) (eqn : i+s = launch k) : d (altered k) s i = signal k s := by
    induction s generalizing i with
    | zero => simp only [Nat.add_zero] at eqn; subst i; simp [d, altered, signal, earlySignal]
    | succ s ih =>
      change absDiff (d (altered k) s i) (d (altered k) s (i+1)) = _
      rw [ih (i+1) (by omega), triangle_congr (b := base) s i
        (fun j _ hj => by simp [altered, show j < launch k by omega]), background]
      simpa only [show launch k - s - 1 = i by omega] using (front s (by omega)).symm
  refine ⟨?_, ?_⟩
  · intro s hs
    rw [triangle_congr (b := base) s 0 (fun j _ hj => by simp [altered, show j < launch k by omega]), background]
    exact leftOK ⟨_,(phase_steps s).2.1⟩
  · rw [arrival _ 0 (by omega)]
    unfold signal launch
    repeat' split
    all_goals omega

set_option maxRecDepth 8192 in
/-- The altered word inserts 173 modulo 210 into the baseline gap from 169 to
179. In particular it can rejoin the identical baseline after one extra term. -/
theorem inserted_wheel (k : Nat) :
    (∀ i, Sifted 210 (liftGap (altered k) i)) ∧
    (∀ i, liftGap (altered k) i < liftGap (altered k) (i+1) ∧
       liftGap (altered k) (i+1) - liftGap (altered k) i ≤ 10) := by
  let p := fun i => liftGap base (i+1)
  have tableOK : ∀ j : Fin 36, (1 ≤ cell 0 j ∧ cell 0 j ≤ 5) ∧
      (labels[col (j.val+1)]! % 210 = (labels[j.val]! % 210 + 2*cell 0 j)%210) ∧
      (4 ≤ j.val → Nat.gcd (labels[j.val]! % 210) 210 = 1) := by decide
  have residue (i : Nat) : p i % 210 = labels[col i]! % 210 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      change (p i + 2 * base i) % 210 = _
      rw [← Nat.mod_add_mod, ih, (phase_steps i).2.2.1]
      exact ((tableOK ⟨_,(phase_steps i).1⟩).2.1).symm
  have safeP (i : Nat) : Sifted 210 (p i) := by
    by_cases h : 4 ≤ i
    · right; right; right; right
      rw [residue]
      have hi : 4 ≤ col i := by simp [col, Nat.not_lt.mpr h]
      exact (tableOK ⟨_,(phase_steps i).1⟩).2.2 hi
    · have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
      rcases this with rfl|rfl|rfl|rfl <;> decide
  have cm : col (launch k) = 26 := by
    unfold col launch; split <;> omega
  have gap : base (launch k) = 5 := by rw [base,cm]; decide
  have placement (i : Nat) : liftGap (altered k) (i+1) =
      if i ≤ launch k then p i else if i=launch k+1 then p (launch k)+4 else p (i-1) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      change liftGap (altered k) (i+1) + 2*altered k i = _
      rw [ih]
      by_cases before : i < launch k
      · simp only [altered,ite_eq_left before,ite_eq_left (show i≤launch k by omega),
          ite_eq_left (show i+1≤launch k by omega)]
        rfl
      · by_cases atCut : i=launch k
        · subst i
          simp [altered, show ¬launch k+1 ≤ launch k by omega]
        · by_cases after : i=launch k+1
          · subst i
            simp [altered, show ¬launch k+1 ≤ launch k by omega,
              show ¬launch k+1 < launch k by omega, show ¬launch k+1+1 ≤ launch k by omega]
            change p (launch k) + 4 + 6 = p (launch k) + 2 * base (launch k)
            rw [gap]
          · have hp : ¬i≤launch k := by omega
            have hq : ¬i+1≤launch k := by omega
            have hn : ¬i+1=launch k+1 := by omega
            simp only [altered,ite_eq_right before,ite_eq_right atCut,ite_eq_right after,
              ite_eq_right hp,ite_eq_right hq,ite_eq_right hn,Nat.add_sub_cancel]
            obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
            rfl
  constructor
  · intro i
    cases i with
    | zero => exact Or.inl rfl
    | succ i =>
      rw [placement]
      split
      · exact safeP _
      · split
        · right; right; right; right
          rw [← Nat.mod_add_mod,residue,cm]
          decide
        · exact safeP _
  · intro i
    cases i with
    | zero => exact (by decide : 2 < 3 ∧ 3-2 ≤ 10)
    | succ i =>
      have small (j : Nat) : 1 ≤ base j ∧ base j ≤ 5 := (tableOK ⟨_,(phase_steps j).1⟩).1
      have small' : 1 ≤ altered k i ∧ altered k i ≤ 5 := by
        unfold altered; split
        · exact small _
        · split
          · decide
          · split
            · decide
            · exact small _
      change _ < liftGap (altered k) (i+1) + 2*altered k i ∧
        liftGap (altered k) (i+1) + 2*altered k i - _ ≤ 10
      omega

/-- Cap ten on the rooted wheel 210 permits a first bad row 60+32k for every k. -/
theorem delayed_wheel210 (k : Nat) :
    ∃ a : Nat → Nat, a 0 = 2 ∧ a 1 = 3 ∧ (∀ i, Sifted 210 (a i)) ∧
      (∀ i, a i < a (i+1) ∧ a (i+1)-a i ≤ 10) ∧
      (∀ s, 1 ≤ s → s < 60+32*k → d a s 0 = 1) ∧ d a (60+32*k) 0 = 3 := by
  obtain ⟨good, bad⟩ := pulse_arrival k
  obtain ⟨before, fail, _⟩ := first_bad_liftGap (altered k) (launch k) good (by omega)
  refine ⟨_, rfl,rfl,(inserted_wheel k).1,(inserted_wheel k).2,?_,?_⟩
  · intro s hl hu
    exact before s hl (by unfold launch; omega)
  · rw [show 60+32*k = launch k+2 by unfold launch; omega, fail, bad]

/-- Exact classification of gap caps for arbitrarily delayed first failures
on the rooted 210 wheel. The lower bound is already forced by the wheel hole. -/
theorem delayed_cap_iff (C : Nat) :
    (∀ N, ∃ (a : Nat → Nat) (s : Nat), N < s ∧ a 0 = 2 ∧ a 1 = 3 ∧
      (∀ i, Sifted 210 (a i)) ∧ (∀ i, a i < a (i+1) ∧ a (i+1)-a i ≤ C) ∧
      (∀ t, 1 ≤ t → t < s → d a t 0 = 1) ∧ d a s 0 ≠ 1) ↔ 10 ≤ C := by
  constructor
  · intro h
    obtain ⟨a,_,_,ha,_,wheel,bounds,_,_⟩ := h 0
    obtain ⟨i,hi⟩ := wheel_cap_optimal 210 (Or.inr rfl) a ha (fun j => (bounds j).1) wheel
    change 10 ≤ a (i+1)-a i at hi
    exact Nat.le_trans hi (bounds i).2
  · intro h N
    obtain ⟨a,ha,hb,wheel,bounds,before,bad⟩ := delayed_wheel210 N
    exact ⟨a,_,by omega,ha,hb,wheel,fun i => ⟨(bounds i).1, Nat.le_trans (bounds i).2 h⟩,
      before, by omega⟩

end Conjecture.Wheel210
