import Conjecture.ShiftMaskMass

namespace Conjecture.ShiftMaskSum
open ShiftMaskMass LucasWindow

def ones : Nat → Nat → Nat
  | 0, _ => 0
  | m+1, t => ones m (t/2) + t%2

def slice (m d : Nat) (f : Nat → Nat) :=
  total (fun r => if ones m r = d then f r else 0) (2^m)

def term (m t r : Nat) := if r ≤ t then hits m 0 (t-r) else 0

def layer (m t d : Nat) := slice m d (term m t)

theorem total_plus (f g : Nat → Nat) (n : Nat) :
    total (fun r => f r + g r) n = total f n + total g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total,total,total,ih]
    omega

theorem slice_split (m d : Nat) (f : Nat → Nat) :
    slice (m+1) d f = slice m d (fun r => f (2*r)) +
      (if d = 0 then 0 else slice m (d-1) (fun r => f (2*r+1))) := by
  unfold slice
  rw [Nat.pow_succ,Nat.mul_comm _ 2,pair_sum]
  have step (i : Nat) : ones (m+1) (2*i) = ones m i ∧
      ones (m+1) (2*i+1) = ones m i + 1 := by
    simp [ones,show 2*i/2=i by omega,show (2*i+1)/2=i by omega,
      show 2*i%2=0 by omega,show (2*i+1)%2=1 by omega]
  cases d with
  | zero => simp only [(step _).1,(step _).2,Nat.succ_ne_zero,↓reduceIte,Nat.add_zero]
  | succ d =>
    simp only [(step _).1,(step _).2,Nat.succ_ne_zero,↓reduceIte,Nat.succ.injEq,
      Nat.add_sub_cancel]
    exact total_plus _ _ _

theorem term_low (m t r : Nat) : term (m+1) (2*t) (2*r) = 2 * term m t r := by
  unfold term
  by_cases h : r≤t
  · rw [ite_eq_left (by omega),ite_eq_left h, halve,
      show (2*t-2*r)/2=t-r by omega,show (2*t-2*r)%2=0 by omega,Nat.sub_zero,Nat.mul_comm]
  simp [h,show ¬2*r≤2*t by omega]

theorem term_borrow (m t r : Nat) :
    term (m+1) (2*t) (2*r+1) = if t=0 then 0 else term m (t-1) r := by
  unfold term
  by_cases h : 2*r+1≤2*t
  · rw [ite_eq_left h,ite_eq_right (by omega),ite_eq_left (by omega),halve,
      show (2*t-(2*r+1))/2=t-1-r by omega,show (2*t-(2*r+1))%2=1 by omega]
    simp
  split <;> split <;> simp_all <;> omega

theorem term_high (m t r : Nat) : term (m+1) (2*t+1) (2*r) = term m t r := by
  unfold term
  by_cases h : r≤t
  · rw [ite_eq_left (by omega),ite_eq_left h,halve,show (2*t+1-2*r)/2=t-r by omega,
      show (2*t+1-2*r)%2=1 by omega]
    simp
  simp [h,show ¬2*r≤2*t+1 by omega]

theorem term_both (m t r : Nat) :
    term (m+1) (2*t+1) (2*r+1) = 2 * term m t r := by
  rw [←term_low]
  simp only [term,Nat.add_le_add_iff_right,Nat.add_sub_add_right]

def prior (m t d : Nat) := if t=0 then 0 else layer m (t-1) d

private theorem double (m d : Nat) (f : Nat → Nat) :
    slice m d (fun i => 2*f i) = 2*slice m d f := by
  unfold slice
  generalize 2^m=n
  induction n with
  | zero => rfl
  | succ n ih => rw [total,total,ih,Nat.mul_add]; split <;> simp

private theorem vanish (m d : Nat) :
    slice m d (fun _ => 0) = 0 := by
  unfold slice
  simp only [ite_self]
  generalize 2^m=n
  induction n <;> simp_all [total]

theorem even_layer (m t d : Nat) :
    layer (m+1) (2*t) d = 2*layer m t d + if d=0 then 0 else prior m t (d-1) := by
  unfold layer
  rw [slice_split]
  simp only [term_low,term_borrow,double]
  by_cases h : t=0
  · simp [h,prior,vanish]
  simp [prior,layer,h]

theorem odd_layer (m t d : Nat) :
    layer (m+1) (2*t+1) d =
      layer m t d + 2*(if d=0 then 0 else layer m t (d-1)) := by
  unfold layer
  rw [slice_split]
  simp only [term_high,term_both,double]
  split <;> simp

theorem even_prior (m t d : Nat) :
    prior (m+1) (2*t) d =
      prior m t d + 2*(if d=0 then 0 else prior m t (d-1)) := by
  cases t with
  | zero => simp [prior]
  | succ t => simp [prior,Nat.mul_succ,odd_layer,show 2*t+2-1=2*t+1 by omega]

theorem odd_prior (m t d : Nat) :
    prior (m+1) (2*t+1) d = layer (m+1) (2*t) d := by
  simp [prior]

theorem list_step (m k a t : Nat) (xs : List Atom) (ht : t < 2^m) :
    slice m k (mass (value ((a,t)::xs)) m) ≤
        layer m t k + slice m k (mass (value xs) m) := by
  have point (r : Nat) : mass (value ((a,t)::xs)) m r ≤ term m t r + mass (value xs) m r := by
    have h := add_le (fun j => binomial (j+a) t) (value xs) m r
    rw [mask m r a t ht] at h
    exact h
  unfold layer slice
  generalize 2^m=n
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have h := point n
    rw [total,total,total]
    split <;> omega

end Conjecture.ShiftMaskSum
