import Conjecture.Pascal
import Conjecture.Obstructions

namespace Conjecture.BinomialRamp

private theorem above_diagonal (n k : Nat) (h : n < k) :
    binomial n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      change binomial n k + binomial n (k+1) = 0
      rw [ih k (by omega), ih (k+1) (by omega)]

private theorem zero_index (n : Nat) : binomial n 0 = 1 := by
  cases n <;> rfl

private theorem positive (n k : Nat) (h : k ≤ n) :
    0 < binomial n k := by
  induction n generalizing k with
  | zero =>
    have : k=0 := by omega
    subst k
    decide
  | succ n ih =>
    cases k with
    | zero => rw [zero_index]; decide
    | succ k =>
      change 0 < binomial n k + binomial n (k+1)
      have := ih k (by omega)
      omega

private theorem pascal (m k : Nat) (hk : 0 < k) :
    binomial (m+1) k = binomial m (k-1) + binomial m k := by
  cases k with
  | zero => omega
  | succ k => rfl

private theorem mono (a b k : Nat) (hab : a ≤ b) :
    binomial a k ≤ binomial b k := by
  induction b with
  | zero =>
    have : a=0 := by omega
    subst a
    exact Nat.le_refl _
  | succ b ih =>
    by_cases eq : a=b+1
    · subst a
      exact Nat.le_refl _
    · have small := ih (by omega)
      cases k with
      | zero => rw [zero_index, zero_index]; omega
      | succ k =>
        change binomial a (k+1) ≤ binomial b k + binomial b (k+1)
        omega

/-- The explicit equality example, translated by the arbitrary baseline `c`.
For dyadic depth `n`, choosing a central `k` gives the extremal coefficient. -/
def ramp (n k c i : Nat) : Nat :=
  c + if i < n then binomial (n-1) k - binomial (n-1-i) k else 0

/-- On the first n entries the successive nontrivial rows of the ramp
are consecutive binomial coefficients, with their lower index decreasing. -/
private theorem internal (n k c j i : Nat) (hj : j < k) (hi : i+j+1 < n) :
    d (ramp n k c) (j+1) i = binomial (n-1-i-(j+1)) (k-(j+1)) := by
  induction j generalizing i with
  | zero =>
    change absDiff (ramp n k c i) (ramp n k c (i+1)) = _
    let m := n-1-i-1
    let R := binomial (n-1) k
    have idx : n-1-i = m+1 := by dsimp [m]; omega
    have idx' : n-1-(i+1) = m := by dsimp [m]; omega
    have left : ramp n k c i = c+(R-binomial (m+1) k) := by
      rw [ramp, ite_eq_left (by omega), idx]
    have right : ramp n k c (i+1) = c+(R-binomial m k) := by
      rw [ramp, ite_eq_left (by omega), idx']
    rw [left, right]
    change absDiff (c+(R-binomial (m+1) k)) (c+(R-binomial m k)) =
      binomial m (k-1)
    have step := pascal m k (by omega)
    have bound : binomial (m+1) k ≤ R :=
      mono _ _ _ (by dsimp [m]; omega)
    unfold absDiff
    omega
  | succ j ih =>
    rw [d, ih i (by omega) (by omega), ih (i+1) (by omega) (by omega)]
    let m := n-1-i-(j+2)
    let l := k-(j+1)
    have idx : n-1-i-(j+1)=m+1 := by dsimp [m]; omega
    have idx' : n-1-(i+1)-(j+1)=m := by dsimp [m]; omega
    have idx'' : k-(j+2)=l-1 := by dsimp [l]; omega
    have step := pascal m l (by dsimp [l]; omega)
    rw [idx, idx', idx'']
    change absDiff (binomial (m+1) l) (binomial m l) = binomial m (l-1)
    unfold absDiff
    omega

private theorem ramp_tail_value (n k c i : Nat) (hi : n-k ≤ i) (h : i<n) :
    ramp n k c i = c+binomial (n-1) k := by
  rw [ramp, ite_eq_left h, above_diagonal (n-1-i) k (by omega), Nat.sub_zero]

private theorem last_cell (n k c : Nat) (hk : 1≤k) (hkn : k<n) :
    d (ramp n k c) k (n-k) = binomial (n-1) k := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  have step := Obstruction.constant_prefix_edge
    (a := ramp n k c) r (n-k) (c+binomial (n-1) k)
    (fun j hj h => ramp_tail_value n k c j hj (by omega))
  rw [show r+1=k by omega, show n-k+r+1=n by omega] at step
  rw [step, ramp, ite_eq_right (by omega), Nat.add_zero]
  unfold absDiff
  omega

private theorem row_k_one (n k c i : Nat) (hk : 1≤k) (hi : i+k<n) :
    d (ramp n k c) k i = 1 := by
  have eq := internal n k c (k-1) i (by omega) (by omega)
  rw [show k-1+1=k by omega, Nat.sub_self] at eq
  simpa only [zero_index] using eq

/-- After the k-th row, the rightmost cell is a pulse of height R−1.
All other entries are zero, so the pulse reaches the tip unchanged. -/
private theorem pulse (n k c t i : Nat) (hk : 1≤k) (hkn : k<n)
    (hi : i+t ≤ n-k-1) :
    d (ramp n k c) (k+1+t) i =
      if i+t = n-k-1 then binomial (n-1) k - 1 else 0 := by
  induction t generalizing i with
  | zero =>
    simp only [Nat.add_zero] at hi ⊢
    rw [d, row_k_one n k c i hk (by omega)]
    by_cases eq : i = n-k-1
    · rw [ite_eq_left eq, show i+1=n-k by omega, last_cell n k c hk hkn]
      have Rpos := positive (n-1) k (by omega)
      unfold absDiff
      omega
    · rw [ite_eq_right eq, row_k_one n k c (i+1) hk (by omega)]
      decide
  | succ t ih =>
    rw [← Nat.add_assoc, d, ih i (by omega), ih (i+1) (by omega)]
    have lt : i+t < n-k-1 := by omega
    rw [ite_eq_right (by omega : i+t ≠ n-k-1)]
    by_cases eq : i+(t+1)=n-k-1
    · rw [ite_eq_left eq, ite_eq_left (by omega : i+1+t=n-k-1)]
      simp [absDiff]
    · rw [ite_eq_right eq, ite_eq_right (by omega : i+1+t≠n-k-1)]
      decide

/-- At every depth n≥2 and every 1≤k<n the equality ramp has endpoints c,
exact range R = binomial (n−1) k, and tip R−1. Taking c>0 gives strictly
positive integer examples. -/
theorem ramp_exact (n k c : Nat) (hn : 2≤n) (hk : 1≤k) (hkn : k<n) :
    ramp n k c 0 = c ∧ ramp n k c n = c ∧
    (∀ i ≤ n, c ≤ ramp n k c i ∧ ramp n k c i ≤ c+binomial (n-1) k) ∧
    ramp n k c (n-1) = c+binomial (n-1) k ∧
    d (ramp n k c) n 0 = binomial (n-1) k - 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [ramp, show 0<n by omega]
  · simp [ramp]
  · intro i hi
    unfold ramp
    split <;> omega
  · exact ramp_tail_value n k c (n-1) (by omega) (by omega)
  · have eq := pulse n k c (n-k-1) 0 hk hkn (by omega)
    rw [show k+1+(n-k-1)=n by omega, Nat.zero_add, ite_eq_left rfl] at eq
    exact eq

end Conjecture.BinomialRamp
