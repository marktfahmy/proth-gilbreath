import Std

namespace Conjecture.ComplementaryEnergy

/-- Two signed filters built by concatenating the first word with the
second and with its negative. The input can be any integral kernel. -/
def filters (f : Nat → Int) : Nat → Nat → Int × Int
  | 0, i => (f i, f i)
  | j+1, i =>
    let p := (filters f j i).1
    let q := (filters f j (i+2^j)).2
    (p+q, p-q)

def energy (f : Nat → Int) (a : Nat) : Nat → Int
  | 0 => 0
  | n+1 => energy f a n + f (a+n)*f (a+n)

private theorem shift (f : Nat → Int) (i n : Nat) :
    energy f (i+1) n = energy f i n + f (i+n)*f (i+n)-f i*f i := by
  induction n with
  | zero => simp [energy]
  | succ n ih =>
    rw [energy,energy,ih,show i+1+n=i+(n+1) by omega]; omega

private theorem cyclic (f : Nat → Int) (a n : Nat) (per : ∀ i, f (i+n)=f i) :
    energy f a n = energy f 0 n := by
  induction a with
  | zero => rfl
  | succ a ih => rw [shift,per,ih]; omega

private theorem parallel (u v : Int) :
    (u+v)*(u+v)+(u-v)*(u-v)=2*(u*u+v*v) := by
  rw [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_sub, Int.mul_sub]
  omega

private theorem split_energy (f : Nat → Int) (j n : Nat) :
    energy (fun i => (filters f (j+1) i).1) 0 n +
    energy (fun i => (filters f (j+1) i).2) 0 n =
    2*(energy (fun i => (filters f j i).1) 0 n +
       energy (fun i => (filters f j i).2) (2^j) n) := by
  induction n with
  | zero => simp [energy]
  | succ n ih =>
    rw [energy,energy,energy,energy,Nat.zero_add,Nat.add_comm (2^j) n]
    have eq := parallel (filters f j n).1 (filters f j (n+2^j)).2
    simp only [filters] at ih ⊢
    omega

/-- Exact total squared response of the complementary pair for every
periodic kernel. A sufficiently long zero pad gives ordinary sliding sums. -/
theorem identity (f : Nat → Int) (j n : Nat) (per : ∀ i, f (i+n)=f i) :
    energy (fun i => (filters f j i).1) 0 n +
    energy (fun i => (filters f j i).2) 0 n =
    2^(j+1)*energy f 0 n := by
  have stable (k i : Nat) : filters f k (i+n)=filters f k i := by
    induction k generalizing i with
    | zero => simp [filters,per]
    | succ k ih =>
      rw [filters,filters,ih,show i+n+2^k=i+2^k+n by omega,ih]
  induction j with
  | zero => simp [filters, Int.two_mul]
  | succ j ih =>
    rw [split_energy,cyclic (fun i => (filters f j i).2) (2^j) n (fun i => congrArg Prod.snd (stable j i)),ih,
      Int.pow_succ _ (j+1),Int.mul_comm _ (2:Int),Int.mul_assoc]

end Conjecture.ComplementaryEnergy
