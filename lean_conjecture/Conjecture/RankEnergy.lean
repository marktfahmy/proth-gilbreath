import Conjecture.ShallowPrimes

namespace Conjecture.RankEnergy

def sign (i : Nat) : Int := if nthPrime (i+1)%4=1 then 1 else -1

def incr (i : Nat) : Nat → Int
  | 0 => 0
  | h+1 => incr i h + sign (i+h)

def mass (A h : Nat) : Nat → Int
  | 0 => 0
  | M+1 => mass A h M + incr (A+M) h * incr (A+M) h

private theorem add (i a b : Nat) : incr i (a+b) = incr i a + incr (i+a) b := by
  induction b with
  | zero => simp [incr]
  | succ b ih => rw [← Nat.add_assoc,incr,ih,show incr (i+a) (b+1)=incr (i+a) b+sign (i+a+b) by rfl,Nat.add_assoc,Int.add_assoc]

private theorem stretch (i P J : Nat) (seq : ∀ l, l+P < J*P → sign (i+l)=sign (i+l+P)) :
    incr i (J*P) = (J:Int)*incr i P := by
  induction J with
  | zero => simp [incr]
  | succ J ih =>
    rw [Nat.succ_mul] at seq ⊢
    have same (j s : Nat) (le : j ≤ J) (lt : s < P) :
        sign (i+j*P+s)=sign (i+s) := by
      induction j with
      | zero => simp
      | succ j step =>
        have lo := Nat.mul_le_mul_right P (show j+1 ≤ J from le)
        rw [Nat.succ_mul] at lo ⊢
        have := seq (j*P+s) (by omega)
        rw [show i+(j*P+s)=i+j*P+s by omega,show i+j*P+s+P=i+(j*P+P)+s by omega] at this
        exact this.symm.trans (step (by omega))
    have clone (p : Nat) (le : p ≤ P) : incr (i+J*P) p=incr i p := by
      induction p with
      | zero => rfl
      | succ p step => rw [incr,incr,step (by omega),same J p (by omega) (by omega)]
    rw [add,ih (fun l lt => seq l (by omega)),clone P (by omega),
      Int.natCast_succ,Int.add_mul,Int.one_mul]

/-- Exact identity of the two unnormalized rank second moments on a patch
of even entries. All ranges are finite, including the starting positions. -/
theorem two_scale (r m A M J : Nat) (depth : r+1 ≤ 2^m)
    (even : ∀ i, A ≤ i → i < A+M+J*2^m → h r i%2=0) :
    mass A (J*2^m) M = (J:Int)^2 * mass A (2^m) M := by
  induction M with
  | zero => simp [mass]
  | succ M ih =>
    have e := stretch (A+M) (2^m) J (by
      intro l lt
      have eq := ShallowPrimes.even_block_prime_period r (A+M+l) m depth
        (fun j hj => even _ (by omega) (by omega))
      unfold sign
      rw [eq])
    rw [mass,mass,e,ih (fun i lo hi => even i lo (by omega)),Int.mul_add,
        Int.pow_succ,Int.pow_one, Int.mul_assoc,Int.mul_assoc]
    simp only [Int.mul_assoc]
    rw [← Int.mul_assoc (incr (A+M) (2^m)),Int.mul_comm (incr (A+M) (2^m)) (J:Int),Int.mul_assoc]

end Conjecture.RankEnergy
