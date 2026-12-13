import Conjecture.RunBirth
import Conjecture.Extremal

namespace Conjecture.ResidueLock

private theorem diff_mod (x y q : Nat) (eq : x%q=y%q) : q ∣ absDiff x y := by
  have a := Nat.mod_add_div x q
  have b := Nat.mod_add_div y q
  unfold absDiff
  cases Nat.le_total x y with
  | inl h =>
    have dv := Nat.dvd_sub (Nat.dvd_mul_right q (y/q)) (Nat.dvd_mul_right q (x/q))
    rwa [show x-y+(y-x) = q*(y/q)-q*(x/q) by omega]
  | inr h =>
    have dv := Nat.dvd_sub (Nat.dvd_mul_right q (x/q)) (Nat.dvd_mul_right q (y/q))
    rwa [show x-y+(y-x) = q*(x/q)-q*(y/q) by omega]

/-- A congruence on one translated segment locks its upper subtriangle. -/
theorem triangle (x : Nat → Nat) (r i n q c : Nat)
    (seq : ∀ j, i ≤ j → j ≤ i+n+1 → d x r j % q = c) :
    q ∣ d x (r+1+n) i := by
  induction n generalizing i with
  | zero => exact diff_mod _ _ q ((seq i (by omega) (by omega)).trans
      (seq (i+1) (by omega) (by omega)).symm)
  | succ n ih =>
    have a := ih i (fun j l h => seq j l (by omega))
    have b := ih (i+1) (fun j l h => seq j (by omega) (by omega))
    rw [← Nat.add_assoc, d]
    exact diff_mod _ _ _ ((Nat.mod_eq_zero_of_dvd a).trans (Nat.mod_eq_zero_of_dvd b).symm)

/-- On a finite interval, modest roots and a large divisor on column J
force exact repetition of the underlying site colors at a dyadic lag.
The half-site word b only needs to model gaps from column J onward. -/
theorem repetition (x b : Nat → Nat) (J q H m T W : Nat)
    (large : H*2^J < q) (fit : J ≤ W) (lag : T+1 = 2^m)
    (scale : ∀ j, J ≤ j → j ≤ T+W → x j = 2*d b 1 j)
    (cap : ∀ t, t ≤ W → d x (T+t) 0 ≤ H)
    (lock : ∀ t, J+t ≤ W → q ∣ d x (T+t) J) :
    ∀ j, J ≤ j → j ≤ W → b j%2=b (j+2^m)%2 := by
  have bound (i t : Nat) (h : i+t ≤ W) : d x (T+t) i ≤ H*2^i := by
    induction i generalizing t with
    | zero => simpa using cap t (by omega)
    | succ i ih =>
      have a := ih t (by omega)
      have v := ih (t+1) (by omega)
      change absDiff (d x (T+t) i) (d x (T+t) (i+1)) ≤ H*2^i at v
      unfold absDiff at v
      rw [Nat.pow_succ,← Nat.mul_assoc]
      omega
  have vanish (t : Nat) (h : t ≤ W-J) : 0 ∣ d x (T+t) J := by
    have e := bound J t (by omega)
    suffices d x (T+t) J=0 by simp [this]
    apply Nat.eq_zero_of_not_pos
    intro p
    have := Nat.le_of_dvd p (lock t (by omega))
    omega
  intro j l u
  have z := RunBirth.horizontal x 0 J T (W-J) vanish (j-J) (by omega)
  obtain ⟨a,z⟩ := z
  rw [Nat.zero_mul,Nat.add_sub_cancel' l, scaled_cone x (d b 1) T j 2
    (fun v vlo vhi => scale v (by omega) (by omega)), ← d_restart,Nat.add_comm 1,lag] at z
  have e := frobenius_jump b m 0 j
  simp only [Nat.zero_add, d] at e
  omega


/-- A seed need not start at a boundary. Its mere presence suffices
to force every gap in the entire underlying interval to be divisible. -/
theorem interior_seed (x : Nat → Nat) (q r m i j : Nat)
    (loc : i ≤ j) (fits : j ≤ i+m+1)
    (seed : ∀ l, l < r → q ∣ x (j+l))
    (row : ∀ t, t ≤ m → q ∣ d x r (i+t)) :
    ∀ k, k ≤ m+r → q ∣ x (i+k) := by
  rcases RunBirth.birth x q i r m row with all|⟨b,lt,ne,mono⟩
  · exact all
  exfalso
  have atseed := (PrimeLandmarks.divisible_seed_iff x q b j 1
    (fun l hl => seed _ (by omega))).mpr (fun l hl => seed _ (by omega)) 0 (by decide)
  have same := (mono (j-i) (by omega)).2
  rw [Nat.add_sub_cancel' loc] at same
  apply ne
  apply Nat.dvd_of_mod_eq_zero
  rw [← same]
  exact Nat.mod_eq_zero_of_dvd atseed

end Conjecture.ResidueLock
