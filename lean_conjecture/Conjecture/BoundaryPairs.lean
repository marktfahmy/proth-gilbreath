import Conjecture.RootContent

namespace Conjecture.BoundaryPairs

def gain (u : Int) : Int := if u ≤ 2 then u else 3-u

def hit (r : Nat) : Int := if r = 1 then 1 else 0

def pairGain (a b : Nat) : Int :=
  max (gain a + gain b) (max (gain ((a : Int)-b)) (gain ((a : Int)+b)))

private theorem credit (r s : Nat) (u : Int)
    (hr : r%2=1) (hs : s%2=1)
    (le : (s : Int) ≤ (r : Int)-2*u ∨ (s : Int) ≤ 2*u-r) :
    (s : Int) + 2*gain u ≤ (r : Int) + 6*hit r + 2*hit s := by
  unfold gain hit
  split <;> split <;> split <;> omega

/-- All three candidate gains are valid with the same endpoint charges.
The charges apply even across visits to one. -/
theorem pair_step (r s t a b : Nat) (odd : r%2=1)
    (first : s = absDiff r (2*a)) (second : t = absDiff s (2*b)) :
    (t : Int) + 2*pairGain a b ≤ (r : Int) + 6*hit r + 8*hit s + 2*hit t := by
  unfold absDiff at first second
  have so : s%2=1 := by omega
  have to : t%2=1 := by omega
  have x := credit r s a odd so (by omega)
  have y := credit s t b so to (by omega)
  have p := credit r t ((a : Int)+b) odd to (by omega)
  have m := credit r t ((a : Int)-b) odd to (by omega)
  have nn : 0 ≤ hit s := by unfold hit; split <;> omega
  unfold pairGain
  omega

def score (z : Nat → Nat) : Nat → Int
  | 0 => 0
  | n+1 => score z n + pairGain (z n) (z (n+1))

def visits (R : Nat → Nat) : Nat → Int
  | 0 => 0
  | n+1 => visits R n + hit (R n)

/-- Positive total score forces a count of units without any uniform height cap. -/
theorem count (R z : Nat → Nat) (odd : ∀ n, R n%2=1)
    (step : ∀ n, R (n+1) = absDiff (R n) (2*z n)) (n : Nat) :
    (R n : Int) + R (n+1) + 2*score z n ≤ (R 0 : Int) + R 1 +
      16*visits R n + 10*hit (R n) + 2*hit (R (n+1)) - 10*hit (R 0) - 2*hit (R 1) := by
  induction n with
  | zero =>
    simp only [score, visits, Nat.zero_add]
    omega
  | succ n ih =>
    have p := pair_step _ _ _ _ _ (odd n) (step n) (step (n+1))
    rw [score, visits]
    omega

theorem prime_count (n : Nat) :
    score (fun t => h t 0) n ≤ 8*visits RootContent.fullRoot n := by
  have c := count RootContent.fullRoot (fun t => h t 0)
    (fun t => prime_left_odd (by omega)) prime_left_step n
  have one : RootContent.fullRoot 0 = 1 := prime_left_one
  have two : RootContent.fullRoot 1 = 1 := by
    have step := prime_left_step 0
    rw [prime_left_one, show h 0 0 = 1 from first_half_gaps.1] at step
    exact step
  rw [one, two, show hit 1=1 by rfl] at c
  have hn : RootContent.fullRoot n%2=1 := prime_left_odd (by omega)
  have hn' : RootContent.fullRoot (n+1)%2=1 := prime_left_odd (by omega)
  have hi (u : Nat) : hit u ≤ 1 := by unfold hit; split <;> omega
  have := hi (RootContent.fullRoot n)
  have := hi (RootContent.fullRoot (n+1))
  omega

def penalty (u : Int) : Int := if u ≤ 2 then 0 else 2*u-3

def reward (a b : Nat) : Int :=
  max 0 (2*(b : Int)-penalty b-penalty a)

def balance (a b : Nat) : Int :=
  reward a b - penalty ((a : Int)-b)

theorem balance_identity (a b : Nat) :
    pairGain a b = (a : Int) - b + balance a b ∧
    gain ((a : Int)+b) ≤ gain a + gain b := by
  unfold pairGain gain balance reward penalty
  split <;> split <;> split <;> split <;> omega

def total (z : Nat → Nat) : Nat → Int
  | 0 => 0
  | n+1 => total z n + balance (z n) (z (n+1))

private theorem telescope (z : Nat → Nat) (n : Nat) :
    score z n = (z 0 : Int) - z n + total z n := by
  induction n with
  | zero => simp [score,total]
  | succ n ih =>
    rw [score,total,ih,(balance_identity (z n) (z (n+1))).1]
    omega

/-- The end height cancels against the sum of the last two full roots. -/
theorem prime_balance (n : Nat) :
    total (fun t => h t 0) n ≤ 8*visits RootContent.fullRoot n := by
  have c := count RootContent.fullRoot (fun t => h t 0)
    (fun t => prime_left_odd (by omega)) prime_left_step n
  have one : RootContent.fullRoot 0 = 1 := prime_left_one
  have two : RootContent.fullRoot 1 = 1 := by
    have step := prime_left_step 0
    rw [prime_left_one, show h 0 0 = 1 from first_half_gaps.1] at step
    exact step
  have last : RootContent.fullRoot (n+1) = absDiff (RootContent.fullRoot n) (2*h n 0) :=
    prime_left_step n
  unfold absDiff at last
  rw [telescope,one,two,show hit 1=1 by rfl] at c
  have init : h 0 0 = 1 := first_half_gaps.1
  have hi (u : Nat) : hit u ≤ 1 := by unfold hit; split <;> omega
  have := hi (RootContent.fullRoot n)
  have := hi (RootContent.fullRoot (n+1))
  omega

end Conjecture.BoundaryPairs
