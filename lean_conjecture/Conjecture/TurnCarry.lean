import Conjecture.TurnProfile

namespace Conjecture.TurnCarry
open TurnSplit RootLyapunov BendWeight

theorem weight_low (m i : Nat) (lt : i < 2^m) :
    weight (m+1) i = 12 * weight m i := by
  induction m generalizing i with
  | zero =>
    have h : i=0 := by simp at lt; exact lt
    simp [h,weight]
  | succ m ih =>
    rw [weight, ih _ (by rw [Nat.pow_succ] at lt; omega), weight, Nat.mul_assoc]

theorem weight_high (m i : Nat) (lt : i < 2^m) :
    weight (m+1) (2^m+i) = 11 * weight m i := by
  induction m generalizing i with
  | zero =>
    have h : i=0 := by simp at lt; exact lt
    simp [h,weight]
  | succ m ih =>
    rw [weight,Nat.pow_succ,show (2^m*2+i)/2=2^m+i/2 by omega,
      show (2^m*2+i)%2=i%2 by omega, ih _ (by rw [Nat.pow_succ] at lt; omega),
      weight,Nat.mul_assoc]

theorem cap (m i : Nat) : weight m i ≤ 12^m := by
  induction m generalizing i with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    rw [weight,Nat.pow_succ]
    exact Nat.mul_le_mul (ih _) (by split <;> omega)

theorem cyclic (m i : Nat) : weight m (2^m+i)=weight m i := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    rw [weight,Nat.pow_succ,show (2^m*2+i)/2=2^m+i/2 by omega,
      show (2^m*2+i)%2=i%2 by omega,ih,weight]

-- A translated interval of relative length 2^m can straddle two
-- consecutive aligned blocks. Their high digits need separate costs.
structure Pair (f : Nat → Nat) (x m A B : Nat) : Prop where
  order : 11*A ≤ 12*B
  left : ∀ i, i < 2^m → f (x+i) ≤ A*weight m i
  right : ∀ i, i < 2^m → f (x+2^m+i) ≤ B*weight m i

theorem children {f x m A B} (h : Pair f x (m+1) A B) :
    Pair f x m (12*A) (11*A) ∧
    Pair f (x+2^m) m (11*A) (12*B) ∧
    Pair f (x+2^m+2^m) m (12*B) (11*B) := by
  have a (i : Nat) (lt : i<2^m) : f (x+i) ≤ 12*A*weight m i := by
    have h₁ := h.left i (by rw [Nat.pow_succ]; omega)
    rw [weight_low _ _ lt] at h₁
    exact Nat.le_trans h₁ (Nat.le_of_eq (by ac_rfl))
  have b (i : Nat) (lt : i<2^m) : f (x+2^m+i) ≤ 11*A*weight m i := by
    have h₁ := h.left (2^m+i) (by rw [Nat.pow_succ]; omega)
    rw [weight_high _ _ lt, ← Nat.add_assoc] at h₁
    exact Nat.le_trans h₁ (Nat.le_of_eq (by ac_rfl))
  have c (i : Nat) (lt : i<2^m) : f (x+2^m+2^m+i) ≤ 12*B*weight m i := by
    have h₁ := h.right i (by rw [Nat.pow_succ]; omega)
    rw [weight_low _ _ lt,Nat.pow_succ,Nat.mul_two, ← Nat.add_assoc] at h₁
    exact Nat.le_trans h₁ (Nat.le_of_eq (by ac_rfl))
  have d (i : Nat) (lt : i<2^m) : f (x+2^m+2^m+2^m+i) ≤ 11*B*weight m i := by
    have h₁ := h.right (2^m+i) (by rw [Nat.pow_succ]; omega)
    rw [weight_high _ _ lt,Nat.pow_succ,Nat.mul_two] at h₁
    simp only [← Nat.add_assoc] at h₁
    exact Nat.le_trans h₁ (Nat.le_of_eq (by ac_rfl))
  have := h.order
  exact ⟨⟨by omega,a,b⟩,⟨by omega,b,c⟩,⟨by omega,c,d⟩⟩

def cost (f c : Nat → Nat) (y r i : Nat) :=
  if c (r+i)=c (r+i+1) then 0 else f (y+i+1)

def charge (f c : Nat → Nat) (y r n : Nat) := sumRange (cost f c y r) 0 n

theorem join (f c : Nat → Nat) (y r L k : Nat) (pos : 0<L) :
    charge f c y r (L+k) ≤
    charge f c y r (L-1) + charge f c (y+L) (r+L) k + f (y+L) := by
  have shift (j : Nat) :
      sumRange (cost f c y r) L j = charge f c (y+L) (r+L) j := by
    unfold charge
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [sumRange,sumRange,ih]
      simp only [cost,Nat.zero_add,← Nat.add_assoc]
  have last : cost f c y r (L-1) ≤ f (y+L) := by
    unfold cost
    rw [show y+(L-1)+1=y+L by omega]
    split <;> omega
  have e : sumRange (cost f c y r) 0 L =
      charge f c y r (L-1) + cost f c y r (L-1) := by
    conv => lhs; arg 3; rw [← Nat.sub_add_cancel pos]
    rw [sumRange,Nat.zero_add]
    rfl
  unfold charge at *
  rw [cat,Nat.zero_add,e,shift]
  omega

theorem stop (f c : Nat → Nat) (y r l n : Nat) (fit : l≤n)
    (calm : Straight c (r+l) (r+n)) :
    charge f c y r n = charge f c y r l := by
  induction fit with
  | refl => rfl
  | @step n le ih =>
    change l ≤ n at le
    have same := calm (r+n) (by omega) (by omega)
    specialize ih (fun i lo hi => calm i lo (by omega))
    unfold charge at *
    rw [sumRange,ih]
    simp [cost,same]


def pot (j m A B : Nat) := (156^j-1)*(A+13*B)*12^m

private theorem budget (j m F G H u : Nat)
    (pay : G + 156*H ≤ 156*(12*F)) (enough : u+155*H ≤ 155*(12*F)) :
    (156^j-1)*G*12^m + (156^(j+1)-1)*H*12^m + u*12^m ≤
      (156^(j+1)-1)*F*12^(m+1) := by
  let t := 156^j-1
  have ep : 0<156^j := Nat.pow_pos (by decide)
  have eq : 156^(j+1)-1=t*156+155 := by
    unfold t
    rw [Nat.pow_succ]
    omega
  have hit := Nat.mul_le_mul_left t pay
  simp only [Nat.mul_add,← Nat.mul_assoc] at hit
  rw [← Nat.add_mul,← Nat.add_mul,eq,Nat.pow_succ, Nat.mul_comm (12^m),
    ← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  change t*G + (t*156+155)*H + u ≤ (t*156+155)*F*12
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul]
  simp only [Nat.mul_right_comm _ F 12, Nat.mul_assoc t 156 12] at *
  omega

-- The two high coefficients control both portions of a translated node.
theorem slide (f a p c : Nat → Nat) (m x y A B r n j : Nat)
    (h : Pair f x m A B) (lo : x≤y) (hi : y<x+2^m)
    (size : n<2^m) (track : Track a p c r n) (hr : rank a p c r n ≤ j) :
    charge f c y r n ≤ pot j m A B := by
  induction m generalizing x y A B r n j with
  | zero =>
    have : n=0 := by simp at size; exact size
    simp [this,charge,sumRange]
  | succ m ih =>
    have pos : 0<2^m := Nat.pow_pos (by decide)
    obtain ⟨one,two,three⟩ := children h
    rw [Nat.pow_succ] at hi size
    have order := h.order
    have cases : ∃ X U V W, Pair f X m U V ∧ Pair f (X+2^m) m V W ∧
        X ≤ y ∧ y < X+2^m ∧ U+13*V ≤ 12*(A+13*B) ∧
        (U+13*V)+156*(V+13*W) ≤ 156*(12*(A+13*B)) ∧
        V+155*(V+13*W) ≤ 155*(12*(A+13*B)) := by
      by_cases before : y<x+2^m
      · exact ⟨x,12*A,11*A,12*B,one,two,lo,before,by omega,by omega,by omega⟩
      · exact ⟨x+2^m,11*A,12*B,11*B,two,three,by omega,by omega,by omega,by omega,by omega⟩
    obtain ⟨X,U,V,W,h₁,h₂,u,v,dom,pay,cover⟩ := cases
    have small : pot j m U V ≤ pot j (m+1) A B := by
      unfold pot
      rw [Nat.pow_succ 12 m, Nat.mul_comm (12^m),← Nat.mul_assoc,
        Nat.mul_right_comm _ (A+13*B) 12,Nat.mul_assoc (156^j-1) 12]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ dom)
    by_cases tiny : n<2^m
    · exact Nat.le_trans (ih X y U V r n j h₁ u v tiny track hr) small
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt tiny)
    subst n
    have lower := track.cut r (2^m-1) (by omega) (by omega)
    rcases branch track m (by omega) with drop|calm
    · cases j with
      | zero => omega
      | succ j =>
        have l := ih X y U V r _ j h₁ u v (by omega) lower (by omega)
        have z := ih (X+2^m) (y+2^m) V W (r+2^m) k (j+1) h₂ (by omega)
          (by omega) (by omega) (track.cut _ _ (by omega) (by omega))
          (Nat.le_trans (upper_rank a p c r m k (by omega)) hr)
        have mid : f (y+2^m) ≤ V*12^m := by
          have t := h₂.left (y-X) (by omega)
          rw [show X+2^m+(y-X)=y+2^m by omega] at t
          exact Nat.le_trans t (Nat.mul_le_mul_left _ (cap m _))
        exact Nat.le_trans (join f c y r _ k pos) (Nat.le_trans (Nat.add_le_add (Nat.add_le_add l z) mid)
          (budget j m _ _ _ _ pay cover))
    · rw [stop f c y r _ _ (by omega) calm.2]
      exact Nat.le_trans (ih X y U V r _ j h₁ u v (by omega) lower (Nat.le_trans calm.1 hr)) small

theorem translated {a p c : Nat → Nat} {m r n j : Nat}
    (size : n<2^m) (track : Track a p c r n) (hr : rank a p c r n ≤ j)
    (y : Nat) (before : y<2^m) :
    charge (weight m) c y r n ≤ (156^j-1)*14*12^m := by
  have h : Pair (weight m) 0 m 1 1 := by
    constructor
    · decide
    · intro i _
      simp
    · intro i _
      simp [cyclic]
  exact slide _ _ _ _ m 0 y 1 1 r n j h (by omega) (by simpa using before) size track hr

end Conjecture.TurnCarry
