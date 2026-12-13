import Conjecture.Edge

namespace Conjecture.PeriodicReset

private theorem invert (x : Nat → Nat) (i n : Nat)
    (even : ∀ j, j < n → x (i+j)%2=0)
    (diag : ∀ j t, j+t+1=n → d x t (i+j) ≤ 1) :
    ∀ j, j < n → x (i+j)=0 := by
  induction n generalizing x with
  | zero => intro j h; omega
  | succ n ih =>
    have last := diag n 0 (by omega)
    change x (i+n) ≤ 1 at last
    have stop : x (i+n)=0 := by have := even n (by omega); omega
    have row : ∀ j, j < n → d x 1 (i+j)=0 := by
      apply ih (d x 1)
      · intro j hj
        change absDiff (x (i+j)) (x (i+j+1))%2=0
        rw [absDiff_bit,even j (by omega),Nat.add_assoc,even (j+1) (by omega)]
      · intro j t ht
        rw [← d_restart]
        exact diag j (1+t) (by omega)
    have all (k : Nat) (le : k ≤ n) : x (i+(n-k))=0 := by
      induction k with
      | zero => simpa using stop
      | succ k ihk =>
        have e := row (n-(k+1)) (by omega)
        change absDiff (x (i+(n-(k+1)))) (x (i+(n-(k+1))+1))=0 at e
        rw [show i+(n-(k+1))+1=i+(n-k) by omega,ihk (by omega)] at e
        unfold absDiff at e
        omega
    intro j h
    simpa [Nat.sub_sub_self (show j ≤ n by omega)] using all (n-j) (by omega)

/-- Only the right boundary must be binary above the cut. A parity period
is then equivalent to a whole integer zero row on the original interval. -/
theorem criterion (a : Nat → Nat) (m i n : Nat)
    (diag : ∀ j t, j+t+1=n → d a (2^m+t) (i+j) ≤ 1) :
    (∀ j, j < n → a (i+j)%2 = a (i+j+2^m)%2) ↔
    (∀ j, j < n → d a (2^m) (i+j)=0) := by
  have jump (j : Nat) := frobenius_jump a m 0 (i+j)
  simp only [Nat.zero_add,d] at jump
  constructor
  · intro per
    have h := invert (d a (2^m)) i n
      (by intro j hj; have := jump j; have := per j hj; omega)
      (by intro j t ht; rw [← d_restart]; exact diag j t ht)
    exact h
  · intro h j hj
    have := jump j
    have := h j hj
    omega

/-- The value at the next endpoint is transmitted along the entire edge.
No condition is placed on the appended input or its successors. -/
theorem transmit (a : Nat → Nat) (r i n : Nat)
    (zeros : ∀ j, j < n → d a r (i+j)=0) :
    ∀ j t, j+t ≤ n → d a (r+t) (i+j) =
      if j+t=n then d a r (i+n) else 0 := by
  intro j t
  induction t generalizing j with
  | zero =>
    intro le
    by_cases e : j=n
    · simp [e]
    · simp [e,zeros j (by omega)]
  | succ t ih =>
    intro le
    rw [← Nat.add_assoc,d,ih j (by omega),show i+j+1=i+(j+1) by omega,
      ih (j+1) (by omega), ite_eq_right (show j+t≠n by omega),show j+1+t=j+(t+1) by omega]
    simp [absDiff]

end Conjecture.PeriodicReset
