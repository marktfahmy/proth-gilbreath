import Conjecture.SignedRadix
namespace Conjecture.LowTableBent
open SignedRadix (scale)

@[reducible] def Bits : Nat → Type
  | 0 => Unit
  | n+1 => Bool × Bits n

instance bitsDecidableEq : (n : Nat) → DecidableEq (Bits n)
  | 0 => by
    change DecidableEq Unit
    infer_instance
  | n+1 => by
    letI := bitsDecidableEq n
    change DecidableEq (Bool × Bits n)
    infer_instance

def sign (b : Bool) : Int := if b then -1 else 1

def character : (n : Nat) → Bits n → Bits n → Int
  | 0, _, _ => 1
  | n+1, a, b => if a.1 && b.1 then -character n a.2 b.2 else character n a.2 b.2

def sum : (n : Nat) → (Bits n → Int) → Int
  | 0, f => f ()
  | n+1, f => sum n (fun x => f (false,x)) + sum n (fun x => f (true,x))

theorem sum_zero (n : Nat) : sum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => change sum n (fun _ => 0) + sum n (fun _ => 0) = 0; omega

theorem sum_neg (n : Nat) (f : Bits n → Int) : sum n (fun x => -f x) = -sum n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum,ih]; omega

theorem sum_mul_left (n : Nat) (t : Int) (f : Bits n → Int) :
    sum n (fun x => t * f x) = t * sum n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum,ih,Int.mul_add]

theorem character_signed (n : Nat) (a b : Bits n) : character n a b = 1 ∨ character n a b = -1 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    have h := ih a.2 b.2
    cases he : (a.1 && b.1) <;> simp only [character,he,ite_false,ite_true,Bool.false_eq_true] <;> omega

theorem orthogonality (n : Nat) (a d : Bits n) :
    sum n (fun b => character n a b * character n d b) = if a = d then scale n else 0 := by
  induction n with
  | zero => cases a; cases d; rfl
  | succ n ih =>
    cases a with
    | mk u a =>
      cases d with
      | mk v d =>
        cases u <;> cases v <;>
          simp only [sum,character,Bool.and_false,Bool.and_true,
            Bool.false_eq_true,ite_false,ite_true,Int.mul_neg,Int.neg_mul,
            sum_neg,ih,Prod.mk.injEq,SignedRadix.scale]
        all_goals split <;> simp_all <;> omega

theorem sum_point (n : Nat) (d : Bits n) (t : Int) :
    sum n (fun a => if a = d then t else 0) = t := by
  induction n with
  | zero => cases d; rfl
  | succ n ih =>
    cases d with
    | mk b d =>
      cases b <;> simp [sum,Prod.mk.injEq,ih,sum_zero]

def walsh (n : Nat) (f : Bits n → Bool) (c d : Bits n) : Int :=
  sum n (fun a => sum n (fun b => (sign (f a) * character n c a) *
    (character n a b * character n d b)))

theorem walsh_exact (n : Nat) (f : Bits n → Bool) (c d : Bits n) :
    walsh n f c d = scale n * (sign (f d) * character n c d) := by
  unfold walsh
  have he : (fun a => sum n (fun b => (sign (f a) * character n c a) *
      (character n a b * character n d b))) =
      (fun a => if a = d then scale n * (sign (f d) * character n c d) else 0) := by
    funext a
    rw [sum_mul_left,orthogonality]
    split
    · rename_i h
      rw [h,Int.mul_comm]
    · simp
  rw [he,sum_point]

theorem walsh_signed (n : Nat) (f : Bits n → Bool) (c d : Bits n) :
    walsh n f c d = scale n ∨ walsh n f c d = -scale n := by
  rw [walsh_exact]
  have hc := character_signed n c d
  cases f d <;> simp only [sign] <;> rcases hc with hc | hc <;> rw [hc] <;> simp
theorem walsh_square (n : Nat) (f : Bits n → Bool) (c d : Bits n) :
    walsh n f c d * walsh n f c d = scale n * scale n := by
  rcases walsh_signed n f c d with h | h <;> simp only [h,Int.neg_mul_neg]

end Conjecture.LowTableBent
