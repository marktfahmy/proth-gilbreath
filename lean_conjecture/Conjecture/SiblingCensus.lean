import Conjecture.RootLyapunov
import Conjecture.GreedyFootprint

namespace Conjecture.SiblingCensus
open RootLyapunov GreedyFootprint

-- Read the added raw site at either end of the growing support.
def score (a : Nat → Nat) (w : Nat → Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | t+1, i =>
    if d a t (i+1) ≤ d a t i then score a w t i + w (i+t+1) (d a t (i+1))
    else score a w t (i+1) + w i (d a t i)

theorem peel (f : Nat → Nat) (i n : Nat) :
    sumRange f i (n+1) = f i + sumRange f (i+1) n := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    rw [sumRange,ih,sumRange,show i+1+n=i+(n+1) by omega]
    omega

theorem cost (a : Nat → Nat) (t i : Nat) :
    d a t i + score a (fun _ x => x) t i = a (leaf a t i) := by
  induction t generalizing i with
  | zero => simp [score,leaf,d]
  | succ t ih =>
    have l := ih i
    have r := ih (i+1)
    rw [d,score,leaf]
    unfold absDiff
    split <;> omega

-- One bill per raw rank, simultaneously for all possible orders and orientations.
theorem charge (a : Nat → Nat) (w : Nat → Nat → Nat) (bill : Nat → Nat)
    (t i : Nat)
    (bound : ∀ u j, u<t → i≤j → j+u≤i+t →
      w j (d a u j) ≤ bill j ∧ w (j+u) (d a u j) ≤ bill (j+u)) :
    score a w t i + bill (leaf a t i) ≤ sumRange bill i (t+1) := by
  induction t generalizing i with
  | zero => simp [score,leaf,sumRange]
  | succ t ih =>
    have l := ih i (fun u j hu hj endp => bound u j (by omega) hj (by omega))
    have r := ih (i+1) (fun u j hu hj endp => bound u j (by omega) (by omega) (by omega))
    have a₁ := (bound t i (by omega) (by omega) (by omega)).1
    have a₂ := (bound t (i+1) (by omega) (by omega) (by omega)).2
    rw [show i+1+t=i+t+1 by omega] at a₂
    rw [score,leaf]
    split
    · rw [sumRange,show i+(t+1)=i+t+1 by omega]
      omega
    · rw [peel]
      omega

theorem light (a : Nat → Nat) (T t i : Nat) :
    T * t ≤ score a (fun _ x => if x<T then 1 else 0) t i * T +
                  score a (fun _ x => x) t i := by
  induction t generalizing i with
  | zero => simp
  | succ t ih =>
    have l := ih i
    have r := ih (i+1)
    rw [score,score,Nat.mul_succ]
    split
    · split <;> simp only [Nat.add_mul,Nat.one_mul,Nat.zero_mul] <;> omega
    · split <;> simp only [Nat.add_mul,Nat.one_mul,Nat.zero_mul] <;> omega

end Conjecture.SiblingCensus
