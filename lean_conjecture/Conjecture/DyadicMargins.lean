import Conjecture.MarkerSquares

namespace Conjecture.DyadicMargins

/-- Two-sided power-of-two estimates. All instances live in this namespace. -/
class Upper (x : Nat) (u : outParam Nat) : Prop where
  bound : x ≤ 2^u
class Lower (x : Nat) (l : outParam Nat) : Prop where
  bound : 2^l ≤ x

scoped instance upperProduct {x y a b : Nat} [hx : Upper x a] [hy : Upper y b] :
    Upper (x*y) (a+b) where
  bound := by rw [Nat.pow_add]; exact Nat.mul_le_mul hx.bound hy.bound

scoped instance lowerProduct {x y a b : Nat} [hx : Lower x a] [hy : Lower y b] :
    Lower (x*y) (a+b) where
  bound := by rw [Nat.pow_add]; exact Nat.mul_le_mul hx.bound hy.bound

scoped instance upperSum {x y a b : Nat} [hx : Upper x a] [hy : Upper y b] :
    Upper (x+y) (max a b+1) where
  bound := by
    have l := Nat.le_trans hx.bound (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_max_left a b))
    have r := Nat.le_trans hy.bound (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_max_right a b))
    rw [Nat.pow_succ]
    omega

scoped instance upperSquare {x a : Nat} [hx : Upper x a] : Upper (x^2) (a+a) where
  bound := by rw [Nat.pow_two]; exact (upperProduct (hx := hx) (hy := hx)).bound
scoped instance lowerSquare {x a : Nat} [hx : Lower x a] : Lower (x^2) (a+a) where
  bound := by rw [Nat.pow_two]; exact (lowerProduct (hx := hx) (hy := hx)).bound

theorem compare {x y a b : Nat} [hx : Upper x a] [hy : Lower y b]
    (gap : a < b) : x < y :=
  Nat.lt_of_le_of_lt hx.bound (Nat.lt_of_lt_of_le
    (Nat.pow_lt_pow_of_lt (by decide : 1<2) gap) hy.bound)

/-- Scale exponents for rectangular tests. The count of time bands dominates
the cap, and the squared target times that count dominates all shortfalls. -/
theorem square_budget {n H D E l h a b e : Nat}
    [Lower n l] [Upper H h] [Lower D a] [Upper D b] [Upper E e]
    (room : 2*b+h+1 < 2*a+l) (saving : e+1 < 2*a+l) :
    D^2*H + E < D^2*n := by
  apply compare
  omega

end Conjecture.DyadicMargins
