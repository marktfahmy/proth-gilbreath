import Gilbreath.PrimeFactors

namespace Gilbreath.RootCorrection

/-- Literal upward correction loop; no floating-point approximation is used
    in its proof, only the integer guess supplied by the library call. -/
def raiseRoot (n guess : Nat) : Nat :=
  if (guess+1)*(guess+1)≤n then raiseRoot n (guess+1) else guess
termination_by n-guess
decreasing_by
  have hmul:=Nat.mul_le_mul_left (guess+1) (show 1≤guess+1 by omega)
  simp only [Nat.mul_one] at hmul
  omega

theorem raiseRoot_spec (n guess : Nat) :
    guess≤raiseRoot n guess ∧ n<(raiseRoot n guess+1)*(raiseRoot n guess+1) := by
  fun_induction raiseRoot n guess with
  | case1 guess h ih =>
    exact ⟨by omega,ih.2⟩
  | case2 guess h => exact ⟨by omega,by omega⟩

def lowerRoot (n : Nat) : Nat → Nat
  | 0 => 0
  | guess+1 =>
    if n<(guess+1)*(guess+1) then lowerRoot n guess else guess+1

theorem lowerRoot_spec (n guess : Nat) (h:n<(guess+1)*(guess+1)) :
    lowerRoot n guess*lowerRoot n guess≤n ∧
      n<(lowerRoot n guess+1)*(lowerRoot n guess+1) := by
  induction guess with
  | zero => simp [lowerRoot]; omega
  | succ guess ih =>
    simp only [lowerRoot]
    split
    · exact ih ‹n<(guess+1)*(guess+1)›
    · constructor
      · omega
      · exact h

theorem lowerRoot_le (n guess : Nat) : lowerRoot n guess≤guess := by
  induction guess with
  | zero => simp [lowerRoot]
  | succ guess ih => simp only [lowerRoot]; split <;> omega

def correctedRoot (n guess : Nat) : Nat := lowerRoot n (raiseRoot n guess)

theorem correctedRoot_exact (n guess : Nat) : correctedRoot n guess=Nat.sqrt n := by
  have hr:=lowerRoot_spec n (raiseRoot n guess) (raiseRoot_spec n guess).2
  have hs:correctedRoot n guess≤Nat.sqrt n :=
    (Gilbreath.Problem.square_bound_iff _ _).mp hr.1
  have ht:=Nat.sqrt_le n
  by_cases he:correctedRoot n guess=Nat.sqrt n
  · exact he
  · have hh:correctedRoot n guess+1≤Nat.sqrt n := by omega
    have hm:=Nat.mul_le_mul hh hh
    change (correctedRoot n guess)*(correctedRoot n guess)≤n ∧
      n<(correctedRoot n guess+1)*(correctedRoot n guess+1) at hr
    omega

theorem correctedRoot_limit (n guess : Nat) (hn:n≤10^18) :
    correctedRoot n guess≤10^9 := by
  rw [correctedRoot_exact]
  have hs:=Nat.sqrt_le n
  by_cases h:Nat.sqrt n≤10^9
  · exact h
  · have hm:=Nat.mul_le_mul (by omega : 1000000001≤Nat.sqrt n)
      (by omega : 1000000001≤Nat.sqrt n)
    omega

theorem correction_products_safe (guess : Nat) (h:guess≤1000004096) :
    guess*guess<2^64 ∧ (guess+1)*(guess+1)<2^64 := by
  have hm:=Nat.mul_le_mul h h
  have hm':=Nat.mul_le_mul (by omega:guess+1≤1000004097) (by omega:guess+1≤1000004097)
  omega

theorem raiseRoot_bound (n guess : Nat) : raiseRoot n guess≤max guess (Nat.sqrt n) := by
  fun_induction raiseRoot n guess with
  | case1 guess h ih =>
    have hs:guess+1≤Nat.sqrt n := (Gilbreath.Problem.square_bound_iff _ _).mp h
    omega
  | case2 guess h => omega

theorem correction_state_bound (n guess : Nat) (hn:n≤10^18) (hg:guess≤1000004096) :
    raiseRoot n guess≤1000004096 ∧ correctedRoot n guess≤1000004096 := by
  have hs:Nat.sqrt n≤10^9 := by
    simpa only [correctedRoot_exact] using correctedRoot_limit n guess hn
  have hb:=raiseRoot_bound n guess
  have hl:=lowerRoot_le n (raiseRoot n guess)
  unfold correctedRoot
  omega

theorem base_limit_u32 (root : Nat) (h:root≤10^9) : root+4096<2^32 := by omega

end Gilbreath.RootCorrection
