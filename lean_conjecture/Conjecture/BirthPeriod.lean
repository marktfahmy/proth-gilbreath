import Init

namespace Conjecture.BirthPeriod

/-- Signed forward differences at stride L, without absolute values. -/
def delta (L : Nat) (f : Nat → Int) : Nat → Nat → Int
  | 0, i => f i
  | k+1, i => delta L f k (i+L) - delta L f k i

private theorem move {q x y : Int} (h : q ∣ x) (e : x=y) : q ∣ y := e ▸ h

private theorem commute {q : Int} {b L : Nat} {f g e : Nat → Int}
    (step : ∀ i, i < b → q ∣ f (i+1) - f i - e i * g i)
    (rep : ∀ i, i+L < b → e (i+L) = e i)
    (k i : Nat) (fit : i+k*L < b) :
    q ∣ delta L f k (i+1) - delta L f k i - e i * delta L g k i := by
  induction k generalizing i with
  | zero => exact step i (by simpa using fit)
  | succ k ih =>
    rw [Nat.succ_mul] at fit
    have u := ih (i+L) (by omega)
    rw [rep i (by omega), show i+L+1=i+1+L by omega] at u
    have h := Int.dvd_sub u (ih i (by omega))
    simp only [delta, Int.mul_sub]
    exact move h (by omega)

/-- One whole layer of periodic multipliers raises the order of
    annihilation by just one, regardless of the period or modulus. -/
theorem integrate {q : Int} {b L k : Nat} {f g e : Nat → Int}
    (step : ∀ i, i < b → q ∣ f (i+1) - f i - e i * g i)
    (rep : ∀ i, i+L < b → e (i+L) = e i)
    (zero : ∀ i, i+k*L ≤ b → q ∣ delta L g k i)
    (i : Nat) (fit : i+(k+1)*L ≤ b) :
    q ∣ delta L f (k+1) i := by
  rw [Nat.succ_mul] at fit
  have aux (j : Nat) (hj : j ≤ L) :
      q ∣ delta L f k (i+j) - delta L f k i := by
    induction j with
    | zero => simp
    | succ j ih =>
      have s := commute step rep k (i+j) (by omega)
      have d := Int.dvd_add s (Int.dvd_mul_of_dvd_right (b := e (i+j))
        (zero (i+j) (by omega)))
      rw [Int.sub_add_cancel] at d
      have h := Int.dvd_add d (ih (by omega))
      rw [show i+(j+1)=i+j+1 by omega]
      exact move h (by omega)
  exact aux L (by omega)

/-- Rows below m may have distinct coefficient tables with a common
    period. Row m is constant modulo q. Index b is included. -/
theorem annihilator (q : Int) (b L m : Nat) (F E : Nat → Nat → Int)
    (top : ∀ i, i ≤ b → q ∣ F m i - F m 0)
    (step : ∀ j, j < m → ∀ i, i < b → q ∣ F j (i+1) - F j i - E j i * F (j+1) i)
    (rep : ∀ j, j < m → ∀ i, i+L < b → E j (i+L) = E j i)
    (i : Nat) (fit : i+(m+1)*L ≤ b) :
    q ∣ delta L (F 0) (m+1) i := by
  induction m generalizing F E i with
  | zero =>
    simp only [Nat.zero_add, Nat.one_mul] at fit
    have d := Int.dvd_sub (top (i+L) fit) (top i (by omega))
    simp only [delta]
    exact move d (by omega)
  | succ m ih =>
    refine integrate (step 0 (by omega)) (rep 0 (by omega)) ?_ i fit
    exact ih (fun j => F (j+1)) (fun j => E (j+1)) top
      (fun j l => step (j+1) (by omega)) (fun j l => rep (j+1) (by omega))

private theorem triple (L k i : Nat) (f : Nat → Int) :
    3 ∣ delta (L*3) f k i - delta L f (k*3) i := by
  induction k generalizing i with
  | zero => simp [delta]
  | succ k ih =>
    have u := ih (i+L*3)
    have v := ih i
    rw [show i+L*3=i+L+L+L by omega] at u
    rw [Nat.succ_mul]
    simp only [delta, show i+L*3=i+L+L+L by omega]
    omega

/-- For modulus three the signed annihilator yields the actual site period,
    at every depth. The last index b is included. -/
theorem ternary {f : Nat → Int} (L b k w : Nat)
    (van : ∀ j, j+k*L ≤ b → 3 ∣ delta L f k j)
    (cap : k ≤ 3^w) (i : Nat) (fit : i+3^w*L ≤ b) :
    3 ∣ f (i+3^w*L) - f i := by
  have more (s j : Nat) (sk : k ≤ s) (hi : j+s*L ≤ b) :
      3 ∣ delta L f s j := by
    induction s generalizing j with
    | zero =>
      have h : k=0 := by omega
      subst k
      exact van j hi
    | succ s ih =>
      by_cases e : k=s+1
      · subst k; exact van j hi
      rw [Nat.succ_mul] at hi
      exact Int.dvd_sub (ih _ (by omega) (by omega)) (ih _ (by omega) (by omega))
  have last := more (3^w) i cap fit
  clear van cap fit more
  suffices h : ∀ a t : Nat, 3 ∣ delta (a*3^w) f 1 t - delta a f (3^w) t by
    have u := h L i
    rw [Nat.mul_comm L, delta, delta, delta] at u
    omega
  clear last
  induction w with
  | zero => simp
  | succ w ih =>
    intro a t
    have u := ih (a*3) t
    have v := triple a (3^w) t f
    rw [Nat.pow_succ, show a*(3^w*3)=a*3*3^w by
      rw [Nat.mul_comm (3^w), Nat.mul_assoc]]
    omega

end Conjecture.BirthPeriod
