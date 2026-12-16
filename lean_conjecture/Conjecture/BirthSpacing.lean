import Conjecture.PrecursorFold

namespace Conjecture.BirthSpacing
open RootLyapunov PrecursorFold

private theorem count (f : Nat → Nat) (q : Nat)
    (bit : ∀ i, f i ≤ 1) (gap : ∀ i j, i < j → f i = 1 → f j = 1 → i+q ≤ j)
    (a n : Nat) :
    q * sumRange f a n ≤ n+(q-1) := by
  have aux (m j : Nat) (hj : a+m ≤ j) (hit : f j = 1) :
      a+q * sumRange f a m ≤ j := by
    induction m generalizing j with
    | zero => simp [sumRange]; omega
    | succ m ih =>
      rw [sumRange]
      have := bit (a+m)
      by_cases e : f (a+m) = 1
      · rw [e, Nat.mul_add, Nat.mul_one]
        have := ih (a+m) (by omega) e
        have := gap (a+m) j (by omega) e hit
        omega
      · rw [show f (a+m) = 0 by omega, Nat.add_zero]
        exact ih j (by omega) hit
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    rw [sumRange]
    have := bit (a+n)
    by_cases e : f (a+n) = 1
    · rw [e, Nat.mul_add, Nat.mul_one]
      have := aux n (a+n) (by omega) e
      omega
    · rw [show f (a+n) = 0 by omega, Nat.add_zero]
      omega

/-- A separated output set costs one rounding error per monotone branch,
    including when the exposure has an arbitrary sequence of lower cutoffs. -/
theorem separated (cs : List Nat) (L f : Nat → Nat) (q a n : Nat)
    (bit : ∀ i, f i ≤ 1) (gap : ∀ i j, i < j → f i = 1 → f j = 1 → i+q ≤ j) :
    q * sumRange (sample cs L f) a n ≤ n + (q-1)*2^cs.length := by
  obtain ⟨I,hlen,hw,hm,he⟩ := distribution cs L a n
  rw [he]
  suffices h : q * mass I f ≤ (I.map Prod.snd).sum + (q-1)*I.length from
    Nat.le_trans h (Nat.add_le_add hm (Nat.mul_le_mul_left _ hlen))
  clear hlen hw hm he
  induction I with
  | nil => simp [mass]
  | cons p I ih =>
    have hn := count f q bit gap p.1 p.2
    change q * (sumRange f p.1 p.2 + mass I f) ≤ p.2 + (I.map Prod.snd).sum +
      (q-1)*(I.length+1)
    rw [Nat.mul_add, Nat.mul_succ]
    omega

theorem coset (cs : List Nat) (L : Nat → Nat) (q b a n : Nat) :
    q * sumRange (sample cs L (fun i => if i%q = b then 1 else 0)) a n ≤
    n + (q-1)*2^cs.length := by
  apply separated _ _ _ _ _ _
  · intro i; split <;> omega
  intro i j lt hi hj
  simp at hi hj
  have u := Nat.mod_add_div i q
  have v := Nat.mod_add_div j q
  have w : i/q < j/q := by
    apply Nat.lt_of_not_ge
    intro h
    have := Nat.mul_le_mul_left q h
    omega
  have := Nat.mul_le_mul_left q (show i/q+1 ≤ j/q from w)
  rw [Nat.mul_succ] at this
  omega

end Conjecture.BirthSpacing
