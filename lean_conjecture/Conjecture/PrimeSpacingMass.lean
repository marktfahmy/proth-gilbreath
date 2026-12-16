import Conjecture.Defs

namespace Conjecture.PrimeSpacingMass

/-- Product of the k+1 integers from a through a+k. -/
private def block (a : Nat) : Nat → Nat
  | 0 => a
  | k+1 => block a k * (a+k+1)

private theorem head (a k : Nat) : block a (k+1) = a * block (a+1) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [block,ih,block,Nat.mul_assoc,show a+(k+1)=a+1+k by omega]

private theorem divisibility (a k M : Nat)
    (all : ∀ j, a ≤ j → j ≤ a+k → j ∣ M) :
    block a k ∣ M * euclidProduct k := by
  induction k generalizing a with
  | zero => simpa [block,euclidProduct] using all a (by omega) (by omega)
  | succ k ih =>
    have lo := ih a (fun j l u => all j l (by omega))
    have hi := ih (a+1) (fun j l u => all j (by omega) (by omega))
    have x : block a (k+1) ∣ (M * euclidProduct k) * (a+k+1) := by
      rw [block]; exact Nat.mul_dvd_mul lo (Nat.dvd_refl _)
    have y : block a (k+1) ∣ (M * euclidProduct k) * a := by
      rw [head,Nat.mul_comm _ a]; exact Nat.mul_dvd_mul_left _ hi
    have z := Nat.dvd_sub x y
    rw [← Nat.mul_sub,show a+k+1-a=k+1 by omega,Nat.mul_assoc,Nat.mul_comm _ (k+1)] at z
    exact z

private theorem lower (a k : Nat) (pos : 0 < a) (le : k ≤ a) :
    2^k * euclidProduct k ≤ block a k := by
  induction k with
  | zero => simp [block,euclidProduct]; omega
  | succ k ih =>
    rw [block,euclidProduct,Nat.pow_succ,Nat.mul_comm (k+1) _,Nat.mul_mul_mul_comm]
    exact Nat.mul_le_mul (ih (by omega)) (by omega)

private theorem strip (p : Nat) (hp : 2 ≤ p) (B : Nat) (hb : 0 < B) :
    ∃ v, 0 < v ∧ v ≤ B ∧ ∀ m, 0 < m → m ≤ B →
      ∃ s k, m = s*k ∧ s ∣ v ∧ ¬ p ∣ k := by
  induction B using Nat.strongRecOn with
  | ind B ih =>
    by_cases small : B < p
    · refine ⟨1,by omega,hb,fun m pos le => ⟨1,m,by simp,Nat.dvd_refl _,?_⟩⟩
      intro h
      have := Nat.le_of_dvd pos h
      omega
    obtain ⟨v,pv,cap,cut⟩ := ih (B/p) (Nat.div_lt_self hb (by omega))
      (Nat.div_pos (by omega) (by omega))
    refine ⟨p*v,Nat.mul_pos (by omega) pv,(Nat.le_div_iff_mul_le (by omega : 0 < p)).mp cap
      |> (fun l => by rwa [Nat.mul_comm] at l),?_⟩
    intro m pos le
    by_cases h : p ∣ m
    · obtain ⟨u,rfl⟩ := h
      have up : 0 < u := Nat.pos_of_ne_zero (fun z => by simp [z] at pos)
      obtain ⟨s,k,eq,sv,free⟩ := cut u up
        ((Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr (by rwa [Nat.mul_comm]))
      exact ⟨p*s,k,by rw [eq,Nat.mul_assoc],Nat.mul_dvd_mul_left _ sv,free⟩
    exact ⟨1,m,by simp,Nat.one_dvd _,h⟩

private theorem multiple (n B : Nat) (hb : 0 < B) :
    ∃ M, 0 < M ∧ M ≤ B^n ∧ ∀ m, 0 < m → m ≤ B →
      (∀ q, IsPrime q → q ∣ m → q < nthPrime n) → m ∣ M := by
  induction n with
  | zero =>
    refine ⟨1,by omega,by simp,?_⟩
    intro m pos _ all
    by_cases u : m = 1
    · rw [u]; exact Nat.dvd_refl _
    obtain ⟨q,hp,dv⟩ := prime_divisor_exists m (by omega)
    exact False.elim (Nat.not_le_of_gt (all q hp dv) hp.1)
  | succ n ih =>
    obtain ⟨M,pM,cap,ok⟩ := ih
    obtain ⟨v,pv,lim,cut⟩ := strip (nthPrime n) (nthPrime_prime n).1 B hb
    refine ⟨v*M,Nat.mul_pos pv pM,?_,?_⟩
    · rw [Nat.pow_succ,Nat.mul_comm]; exact Nat.mul_le_mul cap lim
    intro m pos le all
    obtain ⟨s,k,rfl,sv,free⟩ := cut m pos le
    have kp : 0 < k := Nat.pos_of_ne_zero (fun z => by simp [z] at pos)
    apply Nat.mul_dvd_mul sv
    apply ok k kp (Nat.le_trans (Nat.le_of_dvd pos (Nat.dvd_mul_left k s)) le)
    intro q hq dv
    have b := all q hq (Nat.dvd_trans dv (Nat.dvd_mul_left k s))
    apply Nat.lt_of_not_ge
    intro lo
    have ne : q ≠ nthPrime n := fun e => free (e ▸ dv)
    exact Nat.not_le_of_gt b ((nextPrime_spec (nthPrime n)).2 q ⟨by omega,hq⟩)

theorem estimate (n m : Nat) (hm : 0 < m) (lt : 2*m < nthPrime n) :
    2^m ≤ (2*m)^n := by
  obtain ⟨M,pos,cap,ok⟩ := multiple n (2*m) (by omega)
  have dv := divisibility m m M (fun j l u =>
    ok _ (by omega) (by omega) (fun q _ h =>
      Nat.lt_of_le_of_lt (Nat.le_of_dvd (by omega) h) (by omega)))
  have sz := Nat.le_of_dvd (Nat.mul_pos pos (euclidProduct_pos m)) dv
  apply Nat.le_trans _ cap
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans (lower m m hm (by omega)) sz) (euclidProduct_pos _)


private theorem power_bound (N j u : Nat) (np : 0 < N)
    (hp : 0 < j) (b : 2*(j*N) ≤ 2^u) (lt : u < j) :
    nthPrime N ≤ 2*(j*N) := by
  apply Nat.le_of_not_gt
  intro gt
  have h := Nat.le_trans (estimate N (j*N) (Nat.mul_pos hp np) gt) (Nat.pow_le_pow_left b N)
  rw [← Nat.pow_mul] at h
  exact Nat.not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2)
    (Nat.mul_lt_mul_of_pos_right lt np)) h

/-- A linear times logarithmic upper bound for the zero-based prime enumeration. -/
theorem dyadic (N b : Nat) (np : 0 < N) (fit : N ≤ 2^b) :
    nthPrime N ≤ (4*b+8)*N := by
  rw [show 4*b+8=2*(2*b+4) by omega, Nat.mul_assoc]
  apply power_bound N (2*b+4) (2*b+3) np (by omega) _ (by omega)
  rw [show 2*b+3=(b+1)+2+b by omega, Nat.pow_add,Nat.pow_add,← Nat.mul_assoc]
  have h := Nat.lt_two_pow_self (n := b+1)
  exact Nat.mul_le_mul (by omega) fit

theorem subquadratic (D N : Nat) (big : 2*(16*(D+1))^2 ≤ N) :
    D * nthPrime N ≤ N*N := by
  let q := 16*(D+1)
  let J := N / q
  have qp : 0 < q := by unfold q; omega
  have small : 2*q ≤ J := by
    apply (Nat.le_div_iff_mul_le qp).mpr
    rw [Nat.mul_assoc,← Nat.pow_two]; exact big
  have bound : J*q ≤ N := Nat.div_mul_le_self _ _
  have up : N ≤ J*J := by
    have rem := Nat.mod_lt N qp
    have split := Nat.div_add_mod N q
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ small)
    rw [Nat.mul_assoc,Nat.two_mul]
    have : q ≤ q*J := Nat.le_mul_of_pos_right q (by omega)
    change q ≤ q*(N/q) at this
    unfold J
    omega
  have np : 0 < N := by
    have h := Nat.mul_pos (by omega : 0 < J) qp
    omega
  have Jle : J ≤ 2^J := Nat.le_of_lt Nat.lt_two_pow_self
  have logN : N ≤ 2^(J+J) := by
    rw [Nat.pow_add]
    exact Nat.le_trans up (Nat.mul_le_mul Jle Jle)
  apply Nat.le_trans (Nat.mul_le_mul_left D (dyadic N (J+J) np logN))
  rw [← Nat.mul_assoc]
  apply Nat.mul_le_mul_right _
  apply Nat.le_trans _ bound
  rw [Nat.mul_comm J q]
  unfold q
  rw [Nat.mul_assoc, Nat.mul_left_comm]
  exact Nat.mul_le_mul (by omega) (by omega)

end Conjecture.PrimeSpacingMass
