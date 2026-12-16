import Conjecture.LowTableBent
namespace Conjecture.WalshBudget

open LowTableBent SignedRadix

theorem sum_add (n : Nat) (f g : Bits n → Int) :
    sum n (fun x => f x + g x) = sum n f + sum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum,ih]; omega

theorem sum_sub (n : Nat) (f g : Bits n → Int) :
    sum n (fun x => f x - g x) = sum n f - sum n g := by
  simp only [Int.sub_eq_add_neg,sum_add,sum_neg]

theorem sum_bound (n : Nat) (f : Bits n → Int) (c : Int)
    (h : ∀ x, -c ≤ f x ∧ f x ≤ c) :
    -(scale n * c) ≤ sum n f ∧ sum n f ≤ scale n * c := by
  induction n with
  | zero => simpa [sum,scale] using h ()
  | succ n ih =>
    have h₀ := ih (fun x => f (false,x)) (fun x => h _)
    have h₁ := ih (fun x => f (true,x)) (fun x => h _)
    simp only [sum, scale, Int.mul_assoc]
    omega

def series (n : Nat) : List (Bits n × Int) → Bits n → Int
  | [], _ => 0
  | (a,w)::ts, x => w * character n a x + series n ts x

def coeff (n : Nat) (f : Bits n → Int) (a : Bits n) :=
  sum n (fun x => f x * character n a x)

theorem supported (n : Nat) (l : List (Bits n × Int)) (a : Bits n)
    (miss : a ∉ l.map Prod.fst) : coeff n (series n l) a = 0 := by
  induction l with
  | nil => simp [coeff,series,sum_zero]
  | cons t ts ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at miss
    have eq : t.1 ≠ a := Ne.symm miss.1
    specialize ih miss.2
    unfold coeff at *
    simp only [series,Int.add_mul,Int.mul_assoc,sum_add,sum_mul_left,
      orthogonality,ite_eq_right eq,Int.mul_zero,ih,Int.zero_add]

theorem large_mem (n : Nat) (l : List (Bits n × Int)) (f : Bits n → Int)
    (c : Int) (approximation : ∀ x, -c ≤ f x - series n l x ∧ f x - series n l x ≤ c)
    (a : Bits n) (large : coeff n f a < -(scale n * c) ∨ scale n * c < coeff n f a) :
    a ∈ l.map Prod.fst := by
  apply Classical.byContradiction
  intro miss
  have hz := supported n l a miss
  have h := sum_bound n (fun x => f x * character n a x -
      series n l x * character n a x) c (by
    intro x
    rw [← Int.sub_mul]
    have := approximation x
    rcases character_signed n a x with h|h <;> simp only [h,Int.mul_one, Int.mul_neg] <;> omega)
  rw [sum_sub] at h
  change -(scale n * c) ≤ coeff n f a - coeff n (series n l) a ∧
    coeff n f a - coeff n (series n l) a ≤ scale n * c at h
  omega

theorem packing (n : Nat) (l : List (Bits n × Int)) (f : Bits n → Int)
    (c : Int) (approximation : ∀ x, -c ≤ f x - series n l x ∧ f x - series n l x ≤ c)
    (freq : List (Bits n)) (uniq : freq.Nodup)
    (large : ∀ a ∈ freq, coeff n f a < -(scale n * c) ∨ scale n * c < coeff n f a) :
    freq.length ≤ l.length := by
  have sub : freq ⊆ l.map Prod.fst :=
    fun a mem => large_mem n l f c approximation a (large a mem)
  simpa using uniq.length_le_of_subset sub

end Conjecture.WalshBudget

