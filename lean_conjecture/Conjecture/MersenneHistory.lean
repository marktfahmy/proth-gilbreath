import Conjecture.Obstructions

namespace Conjecture.MersenneHistory

/-- Positive synthetic half-gaps, with a period-three tail. -/
def base : Nat → Nat
  | 0 => 1
  | 1 => 2
  | j+2 => if j%3 = 2 then 6 else 3

def switched (n i : Nat) : Nat := if i=n then 6 else base i

private def phase (s : Nat) : Nat → Nat
  | 0 => if s%3=1 then 0 else 1
  | 1 => if s%3=2 then 2 else 1
  | j+2 => if j%3=s%3 then 0 else 3

private theorem orbit (s i : Nat) : d base (s+1) i = phase s i := by
  induction s generalizing i with
  | zero =>
    change absDiff (base i) (base (i+1)) = _
    cases i with
    | zero => decide
    | succ i =>
      cases i with
      | zero => decide
      | succ i =>
        simp only [base, phase, absDiff]
        (repeat' split) <;> omega
  | succ s ih =>
    rw [d, ih, ih]
    cases i with
    | zero =>
      simp only [phase, absDiff]
      (repeat' split) <;> omega
    | succ i =>
      cases i with
      | zero =>
        simp only [phase, absDiff]
        (repeat' split) <;> omega
      | succ i =>
        simp only [phase, absDiff]
        (repeat' split) <;> omega

private theorem before (n s i : Nat) (h : i+s<n) :
    d (switched n) s i = d base s i :=
  Obstruction.triangle_congr s i (fun j _ hj => by simp [switched, show j ≠ n by omega])

/-- Complementing the last tail bit complements every tail cell ending there. -/
private theorem complement (n s j : Nat) (hn : n%3=0) (right : j+2+(s+1)=n) :
    d (switched n) (s+1) (j+2) + phase s (j+2) = 3 := by
  induction s generalizing j with
  | zero =>
    change absDiff (switched n (j+2)) (switched n (j+2+1)) + _ = 3
    rw [switched, ite_eq_right (by omega), switched, ite_eq_left (by omega)]
    simp only [base, phase, absDiff]
    (repeat' split) <;> omega
  | succ s ih =>
    have old := ih (j+1) (by omega)
    rw [d, before n (s+1) (j+2) (by omega), orbit]
    change absDiff (phase s (j+2)) (d (switched n) (s+1) ((j+1)+2)) + _ = 3
    simp only [phase, absDiff] at *
    (repeat' split at *) <;> omega

/-- Every earlier half-apex is binary and two of every three preceding
diagonal siblings are odd, yet the next half-apex is two at arbitrary depth. -/
theorem saturated_first_failure (n : Nat) (hn : 3 ≤ n) (period : n%3=0) :
    (∀ i, 1 ≤ switched n i ∧ switched n i ≤ 6) ∧
    (∀ s < n, d (switched n) s 0 ≤ 1) ∧ d (switched n) n 0 = 2 ∧
    (∀ j < n, d (switched n) (n-1-j) j % 2 = if j%3=0 then 0 else 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    unfold switched
    split
    · decide
    · cases i with
      | zero => decide
      | succ i =>
        cases i with
        | zero => decide
        | succ i => simp only [base]; split <;> decide
  · intro s hs
    rw [before n s 0 (by omega)]
    cases s with
    | zero => decide
    | succ s => rw [orbit]; simp only [phase]; split <;> decide
  · obtain ⟨k, rfl⟩ : ∃ k, n=k+3 := ⟨n-3, by omega⟩
    have last := complement (k+3) k 0 period (by omega)
    rw [d, before (k+3) (k+2) 0 (by omega), orbit, d,
      before (k+3) (k+1) 1 (by omega), orbit]
    simp only [phase, absDiff, Nat.reduceAdd] at *
    (repeat' split at *) <;> omega
  · intro j hj
    rw [before n (n-1-j) j (by omega)]
    cases time : n-1-j with
    | zero =>
      rw [d]
      cases j with
      | zero => omega
      | succ j =>
        cases j with
        | zero => omega
        | succ j => simp only [base]; (repeat' split) <;> omega
    | succ s =>
      rw [orbit]
      cases j with
      | zero => simp [phase]; split <;> omega
      | succ j =>
        cases j with
        | zero => simp only [phase]; (repeat' split) <;> omega
        | succ j => simp only [phase]; (repeat' split) <;> omega

end Conjecture.MersenneHistory
