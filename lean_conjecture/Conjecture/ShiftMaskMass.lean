import Conjecture.LucasWindow

namespace Conjecture.ShiftMaskMass
open LucasWindow

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

theorem pair_sum (f : Nat → Nat) (n : Nat) :
    total f (2*n) = total (fun i => f (2*i) + f (2*i+1)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,total,total,ih,total,Nat.add_assoc]

theorem common_factor (f : Nat → Nat) (c n : Nat) :
    total (fun i => f i*c) n = total f n*c := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,total,Nat.add_mul]

def hits (m a t : Nat) := total (fun j => binomial (j+a) t % 2) (2^m)

theorem translated (m a t : Nat) (small : t < 2^m) : hits m a t = hits m 0 t := by
  induction a with
  | zero => rfl
  | succ a ih =>
    have move (n : Nat) : total (fun j => binomial (j+(a+1)) t % 2) n + binomial a t%2 =
        total (fun j => binomial (j+a) t % 2) n + binomial (a+n) t%2 := by
      induction n with
      | zero => simp [total]
      | succ n ind =>
        rw [total, total, show n+a=a+n by omega,show n+(a+1)=a+(n+1) by omega]
        omega
    have h := move (2^m)
    rw [bin_period m a t small] at h
    exact (Nat.add_right_cancel h).trans ih

theorem low_bit (i t : Nat) :
    binomial (2*i) t % 2 + binomial (2*i+1) t % 2 =
    binomial i (t/2) % 2 * (2-t%2) := by
  rw [lucas 1 (2*i) t,lucas 1 (2*i+1) t]
  simp only [Nat.pow_one,show 2*i%2=0 by omega, show (2*i+1)%2=1 by omega,
    show 2*i/2=i by omega, show (2*i+1)/2=i by omega]
  rcases show t%2=0 ∨ t%2=1 by omega with e|e <;> simp [e,binomial] <;> omega

theorem halve (m t : Nat) :
    hits (m+1) 0 t = hits m 0 (t/2)*(2-t%2) := by
  simp only [hits,Nat.pow_succ,Nat.mul_comm (2^m) 2,Nat.add_zero]
  rw [pair_sum]
  simp only [low_bit]
  exact common_factor _ _ _

def mass (f : Nat → Nat) (m r : Nat) := total (fun i => d f r i % 2) (2^m)

theorem add_le (a b : Nat → Nat) (m r : Nat) :
    mass (fun i => a i + b i) m r ≤ mass a m r + mass b m r := by
  have lin (i : Nat) : d (fun j => a j+b j) r i % 2 = (d a r i+d b r i)%2 := by
    induction r generalizing i with
    | zero => rfl
    | succ r ih =>
      simp only [d, absDiff]
      have e := ih i
      have e' := ih (i+1)
      omega
  unfold mass
  generalize 2^m = n
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,total,total,lin]
    omega

theorem mask (m r a t : Nat) (small : t < 2^m) :
    mass (fun j => binomial (j+a) t) m r = if r≤t then hits m 0 (t-r) else 0 := by
  have tr (i : Nat) : d (fun j => binomial (j+a) t) r i =
      d (fun j => binomial j t) r (i+a) := by
    induction r generalizing i with
    | zero => rfl
    | succ r ih => rw [d,d,ih,ih,show i+1+a=i+a+1 by omega]
  unfold mass
  by_cases h : r≤t
  · simp only [tr,bin_derivative,ite_eq_left h]
    exact translated m a _ (by omega)
  simp only [tr,bin_derivative,ite_eq_right h,Nat.zero_mod]
  generalize 2^m = n
  induction n <;> simp_all [total]

end Conjecture.ShiftMaskMass
