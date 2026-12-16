import Conjecture.TurnSplit

namespace Conjecture.TurnProfile
open TurnSplit RootLyapunov ShiftMaskSum

-- Tally direction changes at centers 1 through n, with a supplied cost
-- on each digit weight. The final center compares with the padding.
def charge (c : Nat → Nat) (m r : Nat) (f : Nat → Nat) (i : Nat) :=
  if c (r+i) = c (r+i+1) then 0 else f (ones m (i+1))

def bill (c : Nat → Nat) (m r n : Nat) (f : Nat → Nat) :=
  sumRange (charge c m r f) 0 n

theorem digits (m i : Nat) (b : Nat) (fit : i < 2^m) (bit : b ≤ 1) :
    ones (m+1) (b*2^m+i) = ones m i + b := by
  induction m generalizing i with
  | zero =>
    have : i=0 := by simp at fit; exact fit
    simp [this,ones,Nat.mod_eq_of_lt (show b<2 by omega)]
  | succ m ih =>
    rw [ones,Nat.pow_succ,← Nat.mul_assoc]
    have div : (b * 2^m * 2 + i)/2=b*2^m+i/2 := by omega
    have rem : (b * 2^m * 2 + i)%2=i%2 := by omega
    rw [div,rem,ih _ (by rw [Nat.pow_succ] at fit; omega)]
    rw [ones]
    omega

theorem low (m i : Nat) (lt : i < 2^m) : ones (m+1) i=ones m i := by
  simpa using digits m i 0 lt (by decide)

theorem high (m i : Nat) (lt : i < 2^m) : ones (m+1) (2^m+i)=ones m i+1 := by
  simpa using digits m i 1 lt (by decide)

theorem zero (m : Nat) : ones m 0=0 := by
  induction m with
  | zero => rfl
  | succ m ih => simpa using low m 0 (Nat.pow_pos (by decide)) |>.trans ih

theorem narrow (c : Nat → Nat) (r n m : Nat) (f : Nat → Nat)
    (small : n<2^m) : bill c (m+1) r n f = bill c m r n f := by
  unfold bill
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumRange, sumRange, ih (by omega)]
    simp only [charge, Nat.zero_add, low m (n+1) small]

theorem split (c : Nat → Nat) (r k m : Nat) (f : Nat → Nat)
    (small : k < 2^m) :
    bill c (m+1) r (2^m+k) f ≤ bill c m r (2^m-1) f +
    bill c m (r+2^m) k (fun i => f (i+1)) + f 1 := by
  have upper (l : Nat) (fit : l ≤ k) :
      sumRange (charge c (m+1) r f) (2^m) l =
      bill c m (r+2^m) l (fun i => f (i+1)) := by
    unfold bill
    induction l with
    | zero => rfl
    | succ l ih =>
      rw [sumRange,sumRange,ih (by omega)]
      simp only [charge,Nat.zero_add,← Nat.add_assoc]
      rw [Nat.add_assoc (2^m) l 1, high _ _ (by omega)]
  have pos : 0 < 2^m := Nat.pow_pos (by decide)
  have join : charge c (m+1) r f (2^m-1) ≤ f 1 := by
    have z : ones (m+1) (2^m)=1 := by simpa [zero] using high m 0 pos
    unfold charge
    rw [Nat.sub_add_cancel pos,z]
    split <;> omega
  unfold bill at *
  rw [cat,Nat.zero_add,upper k (by omega)]
  have s := narrow c r (2^m-1) m f (by omega)
  unfold bill at s
  have t : sumRange (charge c (m+1) r f) 0 (2^m) =
    sumRange (charge c (m+1) r f) 0 (2^m-1) + charge c (m+1) r f (2^m-1) := by
    conv => lhs; arg 3; rw [← Nat.sub_add_cancel pos]
    rw [sumRange,Nat.zero_add]
  omega

theorem quiet (c : Nat → Nat) (r n m : Nat) (f : Nat → Nat)
    (fit : 2^m ≤ n) (h : Straight c (r+(2^m-1)) (r+n)) :
    bill c (m+1) r n f = bill c m r (2^m-1) f := by
  have pos : 0 < 2^m := Nat.pow_pos (by decide)
  rw [← narrow c r _ m f (by omega)]
  have vanish (b : Nat) (hb : 2^m-1+b ≤ n) :
      sumRange (charge c (m+1) r f) (2^m-1) b=0 := by
    induction b with
    | zero => rfl
    | succ b ih =>
      rw [sumRange,ih (by omega)]
      unfold charge
      rw [ite_eq_left (h _ (by omega) (by omega))]
  unfold bill
  have e := cat (charge c (m+1) r f) 0 (2^m-1) (n-(2^m-1))
  rwa [show 2^m-1+(n-(2^m-1))=n by omega, Nat.zero_add,vanish _ (by omega),
    Nat.add_zero] at e

-- An arbitrary family of Pascal-type majorants. The first parameter
-- counts available bits, the second the support budget, and t is an
-- offset in the digit weight.
theorem majorant (f : Nat → Nat) (B : Nat → Nat → Nat → Nat)
    (grow : ∀ m j t, B m j t ≤ B (m+1) j t)
    (pay : ∀ m j t, B m j t + B m (j+1) (t+1) + f (1+t) ≤ B (m+1) (j+1) t)
    (a p c : Nat → Nat) (m r n j t : Nat)
    (size : n<2^m) (track : Track a p c r n) (hr : rank a p c r n ≤ j) :
    bill c m r n (fun i => f (i+t)) ≤ B m j t := by
  induction m generalizing r n j t with
  | zero =>
    have hn : n = 0 := by simp at size; exact size
    simp [hn,bill,sumRange]
  | succ m ih =>
    by_cases tiny : n<2^m
    · rw [narrow _ _ _ _ _ tiny]
      exact Nat.le_trans (ih r n j t tiny track hr) (grow _ _ _)
    have pos : 0<2^m := Nat.pow_pos (by decide)
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt tiny)
    subst n
    rw [Nat.pow_succ] at size
    have lower := track.cut r (2^m-1) (by omega) (by omega)
    rcases branch track m (by omega) with drop|calm
    · cases j with
      | zero => omega
      | succ j =>
        have l := ih r _ j t (by omega) lower (by omega)
        have u := ih (r+2^m) k (j+1) (t+1) (by omega)
          (track.cut _ _ (by omega) (by omega))
          (Nat.le_trans (upper_rank a p c r m k (by omega)) hr)
        have all := split c r k m (fun i => f (i+t)) (by omega)
        simp only [show ∀ i, i+1+t=i+(t+1) from fun _ => by omega, Nat.zero_add] at all
        have step := pay m j t
        rw [Nat.add_comm 1 t] at step
        exact Nat.le_trans all (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add l u) _)
          (step))
    · rw [quiet c _ _ m _ (by omega) calm.2]
      exact Nat.le_trans (ih r _ j t (by omega) lower (by omega)) (grow _ _ _)


def layerBound (j k : Nat) :=
  if k=0 then 0 else binomial (j+k-1) k

private theorem layer_step (j k t : Nat) :
    layerBound j (k-t) + layerBound (j+1) (k-(t+1)) +
      (if 1+t=k then 1 else 0) ≤ layerBound (j+1) (k-t) := by
  rcases Nat.lt_trichotomy k (t+1) with small|eq|big
  · simp [show k-t=0 by omega, show k-(t+1)=0 by omega,
      show 1+t≠k by omega,layerBound]
  · simp only [show k-t=1 by omega, show k-(t+1)=0 by omega, show 1+t=k by omega,
      layerBound, Nat.one_ne_zero, ite_true, ite_false, Nat.add_sub_cancel,
      Nat.add_zero]
    rw [binomial,LucasWindow.bin_zero]
    simp [Nat.add_comm]
  · obtain ⟨u,e⟩ := Nat.exists_eq_add_of_le (show 2≤k-t by omega)
    simp only [show k-t=u+1+1 by omega,show k-(t+1)=u+1 by omega,show 1+t≠k by omega,
      layerBound, Nat.succ_ne_zero, ite_false, Nat.add_zero,
      show j+(u+1+1)-1=j+u+1 by omega,
      show j+1+(u+1)-1=j+u+1 by omega,
      show j+1+(u+1+1)-1=j+u+1+1 by omega]
    conv => rhs; rw [binomial]
    omega

theorem layer {a p c : Nat → Nat} {m r n j : Nat}
    (size : n<2^m) (track : Track a p c r n) (hr : rank a p c r n ≤ j) (k : Nat) :
    bill c m r n (fun i => if i=k then 1 else 0) ≤ layerBound j k :=
  majorant (fun i => if i=k then 1 else 0) (fun _ l t => layerBound l (k-t))
    (fun _ _ _ => Nat.le_refl _) (fun _ l t => layer_step l k t)
    a p c m r n j 0 size track hr

-- Geometric decay, with integral coefficients at any chosen precision.
def decay (b m i : Nat) := if i≤m then b^(m-i)*(b-1)^i else 0

theorem decay_step (b m t : Nat) (_pos : 1 ≤ b) :
    b * decay b m (t+1) ≤ (b-1)*decay b m t := by
  by_cases h : t+1≤m
  · simp only [decay,h,show t≤m by omega,ite_true, show m-t=m-(t+1)+1 by omega]
    rw [Nat.pow_succ,Nat.pow_succ]
    apply Nat.le_of_eq
    ac_rfl
  · simp [decay,h]

private theorem weighted_step (b m j t : Nat) (pos : 1≤b) :
    (b^j-1)*decay b m t + (b^(j+1)-1)*decay b m (t+1) + decay b m (1+t) ≤
    (b^(j+1)-1)*decay b m t := by
  have h := Nat.mul_le_mul_left (b^j) (decay_step b m t pos)
  have ep : 1 ≤ b^j := Nat.pow_pos pos
  have ep' : 1 ≤ b^(j+1) := Nat.pow_pos pos
  rw [← Nat.mul_assoc,← Nat.pow_succ,← Nat.mul_assoc,Nat.mul_sub,
    Nat.mul_one,← Nat.pow_succ,Nat.sub_mul] at h
  rw [Nat.add_comm 1 t,Nat.sub_mul,Nat.sub_mul,Nat.sub_mul,
    Nat.one_mul,Nat.one_mul]
  have f := Nat.mul_le_mul_right (decay b m t) ep
  have g := Nat.mul_le_mul_right (decay b m (t+1)) ep'
  rw [Nat.one_mul] at f g
  change b^(j+1)*decay b m (t+1) ≤ b^(j+1)*decay b m t - b^j*decay b m t at h
  have big : b^j*decay b m t ≤ b^(j+1)*decay b m t :=
    Nat.mul_le_mul_right _ (by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ pos)
  omega

theorem discounted {a p c : Nat → Nat} {m r n j : Nat}
    (size : n<2^m) (track : Track a p c r n) (hr : rank a p c r n ≤ j)
    (b : Nat) (pos : 1≤b) :
    bill c m r n (decay b m) ≤ (b^j-1)*b^m := by
  have h := majorant (decay b m) (fun _ l t => (b^l-1)*decay b m t)
    (fun _ _ _ => Nat.le_refl _) (fun _ l t => weighted_step b m l t pos)
    a p c m r n j 0 size track hr
  have z : decay b m 0=b^m := by simp [decay]
  rw [z] at h
  exact h

def volume : Nat → Nat → Nat
  | 0, _ => 0
  | _+1, 0 => 0
  | m+1, j+1 => volume m j + volume m (j+1) + 1

theorem total_turns {a p c : Nat → Nat} {m r n j : Nat}
    (size : n<2^m) (track : Track a p c r n) (hr : rank a p c r n ≤ j) :
    bill c m r n (fun _ => 1) ≤ volume m j := by
  apply majorant (fun _ => 1) (fun l i _ => volume l i) _ _ a p c m r n j 0 size track hr
  · intro m j t
    cases j with
    | zero => cases m <;> simp [volume]
    | succ j => rw [volume]; omega
  · intro m j t
    exact Nat.le_refl _

end Conjecture.TurnProfile
