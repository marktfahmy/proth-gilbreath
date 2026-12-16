import Conjecture.TurnCarry
import Conjecture.DivisorGrid

namespace Conjecture.TurnCertificate
open TurnSplit TurnCarry BendWeight RecordLoss GreedyFootprint MeshContent
open RootLyapunov (sumRange)
open ExploreNewton HighBends ShiftMaskSum ShiftMaskMass

def extend (p : Nat → Nat) (t : Nat) := p (t-1)
def dir (p : Nat → Nat) (t : Nat) := p t - p (t+1)

theorem extendsPath {p n} (h : Moves p n) : Moves (extend p) (n+1) := by
  refine ⟨h.1,?_⟩
  intro i hi
  cases i with
  | zero => simp [extend]
  | succ i => exact h.2 i (by omega)

theorem actual (a : Nat → Nat) (s : Nat) : Moves (pathColumn a s) s := by
  constructor
  · exact Nat.eq_zero_of_le_zero (by simpa using pathColumn_fit a s s)
  intro i hi
  have h := leaf_bounds (d a i) (i+1-i) (pathColumn a s (i+1))
  rw [← path_restart a s i (i+1) (by omega) hi] at h
  omega

def fee (m w : Nat) (p : Nat → Nat) (i : Nat) :=
  if i+1 < 2^w ∨ event primeColor (extend p) i = 0 then 0 else 2*weight m (i+1)

theorem account (m w : Nat) (p : Nat → Nat) (s : Nat) :
    toll (weight m) primeColor (extend p) w (s+1) = sumRange (fee m w p) 0 s := by
  induction s with
  | zero => rfl
  | succ s ih => rw [toll,sumRange,ih,Nat.zero_add]; rfl

theorem cheap (m w : Nat) (p : Nat → Nat) (i : Nat) :
    fee m w p i ≤ 2*12^m := by
  have := cap m (i+1)
  unfold fee
  split <;> omega

private theorem lift_bit (p : Nat → Nat) (t : Nat) :
    d primeColor (t+1) (extend p (t+1)) % 2 = bit h1 t (p t) := by
  have z := halfRow_color t (p t)
  rw [bitRow_exact] at z
  exact z.symm

private theorem inner (m w r n s : Nat) (p : Nat → Nat) (mv : Moves p s)
    (fit : r+n ≤ s) (b : Nat) (same : ∀ t,r≤t → t≤r+n → bit h1 t (p t) = b)
    (i : Nat) (inside : i+2 ≤ n) :
    fee m w p (r+i+1) ≤
      if b=1 then 2*cost (weight m) (dir p) (r+1) r i else 0 := by
  have eq (cond : b=0 ∨ dir p (r+i) = dir p (r+i+1)) :
      event primeColor (extend p) (r+i+1)=0 := by
    have e := mv.2 (r+i) (by omega)
    have u := mv.2 (r+i+1) (by omega)
    unfold event
    rw [lift_bit p (r+i+1),lift_bit p (r+i+2),
      same _ (by omega) (by omega),same _ (by omega) (by omega)]
    unfold dir at cond
    simp only [extend,Nat.add_sub_cancel]
    rw [show r+i+1+2-1=r+i+1+1 by omega]
    rw [ite_eq_left (by exact ⟨True.intro,by omega⟩)]
  have bb : b≤1 := by
    have := same r (by omega) (by omega)
    unfold bit at this
    omega
  unfold cost fee
  by_cases odd : b=1
  · rw [ite_eq_left odd,show r+1+i=r+i+1 by omega]
    by_cases quiet : dir p (r+i)=dir p (r+i+1)
    · rw [eq (.inr quiet)]; simp
    · rw [ite_eq_right quiet]
      split <;> try omega
  · rw [eq (.inl (by omega))]
    simp

-- The block [r,r+n] pays for consecutive sign events including its
-- terminal join. Allow splitting a long plateau at any internal cut.
def price (p : Nat → Nat) (r n : Nat) :=
  if bit h1 r (p r)=1 then 4+28*(156^rank h1 p (dir p) r n-1) else 4

theorem block (m w r n s : Nat) (p : Nat → Nat) (mv : Moves p s)
    (fit : r+n ≤ s) (large : s+1 < 2^m)
    (same : ∀ t, r ≤ t → t ≤ r+n → bit h1 t (p t) = bit h1 r (p r)) :
    sumRange (fee m w p) r (n+1) ≤ price p r n * 12^m := by
  let g := fee m w p
  have first := cheap m w p r
  cases n with
  | zero =>
    simp only [sumRange,Nat.zero_add,Nat.add_zero,price]
    split <;> try rw [Nat.add_mul]
    all_goals omega
  | succ n =>
    let b := bit h1 r (p r)
    let f := cost (weight m) (dir p) (r+1) r
    have bound (j : Nat) (hj : j≤n) :
        sumRange g (r+1) j ≤ if b=1 then 2*sumRange f 0 j else 0 := by
      induction j with
      | zero => simp [sumRange]
      | succ j ih =>
        specialize ih (by omega)
        have h : g (r+j+1) ≤ if b=1 then 2*f j else 0 :=
          inner m w r (n+1) s p mv fit b same j (by omega)
        rw [sumRange,sumRange,Nat.zero_add,show r+1+j=r+j+1 by omega]
        by_cases z : b=1 <;> simp only [z,ite_true,ite_false] at ih h ⊢ <;> omega
    have mid := bound n (Nat.le_refl _)
    have last : g (r+1+n) ≤ 2*12^m := cheap m w p _
    change g r ≤ _ at first
    change sumRange g r (n+1+1) ≤ _
    rw [show n+1+1=1+(n+1) by omega,TurnSplit.cat]
    conv => lhs; rhs; rw [sumRange]
    have start : sumRange g r 1 = g r := by simp [sumRange]
    rw [start]
    unfold price
    by_cases hb : b=1
    · rw [ite_eq_left hb,Nat.add_mul,Nat.mul_assoc]
      rw [ite_eq_left hb] at mid
      have h : Track h1 p (dir p) r (n+1) := by
        refine ⟨?_,fun i l u => (same i l u).trans hb⟩
        intro i l u
        have := mv.2 i (by omega)
        unfold dir
        omega
      have z := translated (m:=m) (by omega) h (Nat.le_refl _) (r+1) (by omega)
      change sumRange f 0 (n+1) ≤ _ at z
      rw [sumRange,Nat.mul_right_comm] at z
      omega
    · rw [ite_eq_right hb]
      rw [ite_eq_right hb] at mid
      omega


-- Each tile covers rows [r,r+n]. Consecutive tiles need not have
-- different heights or the same length.
inductive Cover (p : Nat → Nat) : Nat → Nat → Prop
  | nil : Cover p 0 0
  | step {r n b : Nat} (prev : Cover p r b)
      (same : ∀ t,r≤t → t≤r+n → bit h1 t (p t) = bit h1 r (p r)) :
      Cover p (r+n+1) (b+price p r n)

theorem payment {s m k b : Nat} {p : Nat → Nat}
    (w : Nat) (size : s+1 < 2^m) (mv : Moves p s)
    (tiles : Cover p k b) (fit : k≤s+1) :
    sumRange (fee m w p) 0 k ≤ b*12^m := by
  induction tiles with
  | nil => simp [sumRange]
  | @step r n b prev same ih =>
    have hb := block m w r n s p mv (by omega) size same
    rw [Nat.add_assoc, TurnSplit.cat, Nat.zero_add, Nat.add_mul]
    exact Nat.add_le_add (ih (by omega)) hb

-- Incorporates the actual prime colors, including the extra derivative
-- from prime signs to half-gap parities.
theorem test {s m b : Nat} {p : Nat → Nat} (w d₀ : Nat)
    (size : s+1 < 2^m) (mv : Moves p s) (tiles : Cover p (s+1) b)
    (take : Nat → Nat → Nat)
    (ok : ∀ t i, take t i ≠ 0 →
      2^w ≤ t ∧ i+t ≤ s+1 ∧ take t i ≤ d primeColor t i % 2) :
    ShiftMaskSum.slice m d₀ (fun t => total (take t) (2^m)) * 6^m ≤
      (b+1)*12^m * 6^d₀ := by
  have h := weighted primeColor _ (s+1) m w d₀ (extendsPath mv) size
    (by omega) take ok
  rw [account] at h
  have cost := payment w size mv tiles (Nat.le_refl _)
  rw [sumRange] at cost
  rw [Nat.add_mul b 1,Nat.one_mul]
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.add_le_add (by omega) (cap _ _)))

-- An upper bound only on the odd-mass bases of odd plateaus.
def Sparse (s J : Nat) : Prop :=
  ∀ r u, r≤u → u≤s →
    value h1 s r = value h1 s u → value h1 s r % 2=1 →
    support h1 (pathColumn h1 s) r (u-r) ≤ J

private theorem greedy_cover {s J : Nat} (thin : Sparse s J) (u : Nat) (fit : u ≤ s) :
    ∃ b, Cover (pathColumn h1 s) (u+1) b ∧
      b ≤ (value h1 s 0 - value h1 s u + 1) * (4+28*(156^J-1)) := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    let v := value h1 s
    let p := pathColumn h1 s
    obtain ⟨r,hr,first⟩ := least_nat_witness
      (P:=fun r => v r=v u) ⟨u,rfl⟩
    have lo : r≤u := first u rfl
    let K := 4+28*(156^J-1)
    have same (i : Nat) (l : r≤i) (h : i≤r+(u-r)) :
        bit h1 i (p i) = bit h1 r (p r) := by
      have l₁ : v i ≤ v r := DivisorGrid.down _ _ _ _ l (by omega)
      have l₂ : v u ≤ v i := DivisorGrid.down _ _ _ _ (by omega) fit
      change v i%2=v r%2
      omega
    have per : price p r (u-r) ≤ K := by
      unfold price
      split
      · rename_i active
        have lim := thin r u lo fit hr active
        have rnk : rank h1 p (dir p) r (u-r) ≤ J := by
          change support h1 p r (u-r) ≤ J at lim
          unfold rank
          dsimp only
          split <;> omega
        have hpow := Nat.pow_le_pow_right (by decide : 0<156) rnk
        unfold K
        omega
      · unfold K; omega
    have prev : ∃ b, Cover p r b ∧ b ≤ (v 0-v u)*K := by
      cases r with
      | zero => exact ⟨0,.nil,Nat.zero_le _⟩
      | succ r =>
        obtain ⟨b,pr,bnd⟩ := ih r (by omega) (by omega)
        have e : v r ≠ v u := fun eq => Nat.not_succ_le_self r (first _ eq)
        have one : v u ≤ v r := DivisorGrid.down _ _ _ _ (by omega) fit
        have two : v r ≤ v 0 := DivisorGrid.down _ _ _ _ (by omega) (by omega)
        exact ⟨b,pr,Nat.le_trans bnd
          (Nat.mul_le_mul_right K (show v 0-v r+1 ≤ v 0-v u by omega))⟩
    obtain ⟨b,pr,bd⟩ := prev
    have all := Cover.step pr same
    rw [Nat.add_sub_of_le lo] at all
    refine ⟨_,all,?_⟩
    rw [Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add bd per

theorem greedy_test {s m J : Nat} (w d₀ : Nat) (size : s+1 < 2^m)
    (thin : Sparse s J)
    (take : Nat → Nat → Nat)
    (ok : ∀ t i, take t i ≠ 0 →
      2^w ≤ t ∧ i+t ≤ s+1 ∧ take t i ≤ d primeColor t i % 2) :
    ShiftMaskSum.slice m d₀ (fun t => total (take t) (2^m)) * 6^m ≤
      ((value h1 s 0 - value h1 s s + 1) * (4+28*(156^J-1))+1)*12^m * 6^d₀ := by
  obtain ⟨_,tiles,bnd⟩ := greedy_cover thin s (Nat.le_refl _)
  exact Nat.le_trans (test w d₀ size (actual h1 s) tiles take ok)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right bnd _)))

end Conjecture.TurnCertificate
