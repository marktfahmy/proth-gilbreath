import Conjecture.StripPotential

namespace Conjecture.StripCensus
open StripPotential

-- A bit may mark any non-unit start with an active driver in the next k slots.
def Marks (J k : Nat) (w : Nat → Nat) : Prop :=
    ∀ t, w t ≤ 1 ∧ (w t ≠ 0 → 0 < peak J t (J+1) ∧
      ∃ s, t ≤ s ∧ s < t+k ∧ 0 < h s J)

def tally (w : Nat → Nat) (A : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => tally w A n + w (A+n)

theorem tally_join (w : Nat → Nat) (A n m : Nat) :
    tally w A (n+m) = tally w A n + tally w (A+n) m := by
  induction m with
  | zero => simp [tally]
  | succ m ih => rw [←Nat.add_assoc,tally,ih,tally,←Nat.add_assoc,←Nat.add_assoc]

theorem tally_le {w : Nat → Nat} {J k : Nat} (hw : Marks J k w) (A n : Nat) :
    tally w A n ≤ n := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    have := (hw (A+n)).1
    rw [tally]
    omega

theorem clean (J k A n : Nat) {w : Nat → Nat} (hw : Marks J k w)
    (pos : 0 < k) (hc : cap J A n 0) :
    tally w A n + (k+J)*F J (A+n) ≤ (k+J)*F J A + (k+J) := by
  induction n using Nat.strongRecOn generalizing A with
  | ind n ih =>
    by_cases short : n < k+J
    · have a := tally_le hw A n
      have b := strip_growth J A n 0 hc
      have c := Nat.mul_le_mul_left (k+J) (show F J (A+n) ≤ F J A by omega)
      omega
    by_cases empty : w A = 0
    · have pre := strip_growth J A 1 0 (by intro t l u; exact hc t l (by omega))
      have le := Nat.mul_le_mul_left (k+J) (show F J (A+1) ≤ F J A by omega)
      have recu := ih (n-1) (by omega) (A+1) (by intro t l u; exact hc t (by omega) (by omega))
      rw [show A+1+(n-1) = A+n by omega] at recu
      have join := tally_join w A 1 (n-1)
      rw [show 1+(n-1)=n by omega,show tally w A 1 = 0 by simp [tally,empty]] at join
      omega
    · obtain ⟨bad,s,l,u,a⟩ := (hw A).2 empty
      have dr := drive J A (k+J) 0 (by intro t lo up; exact hc t lo (by omega))
        ⟨s,l,by omega,a⟩ bad
      have le := Nat.mul_le_mul_left (k+J) dr
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_zero,Nat.add_zero] at le
      have recu := ih (n-(k+J)) (by omega) (A+(k+J))
        (by intro t lo up; exact hc t (by omega) (by omega))
      rw [show A+(k+J)+(n-(k+J)) = A+n by omega] at recu
      have join := tally_join w A (k+J) (n-(k+J))
      rw [show k+J+(n-(k+J))=n by omega] at join
      have b := tally_le hw A (k+J)
      omega

-- Intervals are charged once for a clean piece, or by length and peak for a burst.
inductive Cover (J k : Nat) : Nat → Nat → Nat → Prop
  | nil (A) : Cover J k A 0 0
  | good {A n m cost} (hc : cap J A n 0) (tail : Cover J k (A+n) m cost) :
      Cover J k A (n+m) (k+J+cost)
  | burst {A n m Q cost} (hc : cap J A n Q) (tail : Cover J k (A+n) m cost) :
      Cover J k A (n+m) (n+(k+J)*((J+1)*Q)+cost)

theorem census {J k A n cost : Nat} {w : Nat → Nat} (hw : Marks J k w)
    (pos : 0 < k) (cover : Cover J k A n cost) :
    tally w A n + (k+J)*F J (A+n) ≤ (k+J)*F J A + cost := by
  induction cover with
  | nil => simp [tally]
  | @good A n m cost hc tail ih =>
    have c := clean J k A n hw pos hc
    rw [tally_join,←Nat.add_assoc]
    omega
  | @burst A n m Q cost hc tail ih =>
    have c := Nat.mul_le_mul_left (k+J) (strip_growth J A n Q hc)
    rw [Nat.mul_add] at c
    have s := tally_le hw A n
    rw [tally_join,←Nat.add_assoc]
    omega

end Conjecture.StripCensus
