import Conjecture.HighBends
import Conjecture.RootLyapunov

namespace Conjecture.TurnSplit
open RootLyapunov

-- c t is the direction from row t to row t+1. Its value just beyond
-- the last move is a padding direction, used at a join.
def Track (a p c : Nat → Nat) (r n : Nat) : Prop :=
  (∀ t, r ≤ t → t < r+n → p t = p (t+1)+c t ∧ c t ≤ 1) ∧
  ∀ t, r ≤ t → t ≤ r+n → d a t (p t)%2=1

def bit (a : Nat → Nat) (r i : Nat) := d a r i%2

def support (a p : Nat → Nat) (r n : Nat) :=
  sumRange (bit a r) (p (r+n)) (n+1)

def Edge (a p c : Nat → Nat) (r n : Nat) : Prop :=
  (c (r+n)=0 ∧ bit a r (p (r+n))=1) ∨
  (c (r+n)=1 ∧ bit a r (p (r+n)+n)=1)

instance (a p c : Nat → Nat) (r n : Nat) : Decidable (Edge a p c r n) := by
  unfold Edge
  infer_instance

def rank (a p c : Nat → Nat) (r n : Nat) :=
  let s := support a p r n
  if s%2=1 ∧ Edge a p c r n then s-1 else s

theorem cat (f : Nat → Nat) (a b c : Nat) :
    sumRange f a (b+c) = sumRange f a b + sumRange f (a+b) c := by
  induction c with
  | zero => simp [sumRange]
  | succ c ih =>
    rw [Nat.add_succ, sumRange, ih]
    conv => rhs; rhs; rw [sumRange]
    rw [Nat.add_assoc a,Nat.add_assoc]

theorem contains (f : Nat → Nat) (a l i : Nat) (lo : a ≤ i) (hi : i<a+l) :
    f i ≤ sumRange f a l := by
  have e := cat f a (i-a+1) (l-(i-a+1))
  rw [show i-a+1+(l-(i-a+1))=l by omega] at e
  conv at e => rhs; lhs; rw [sumRange, Nat.add_sub_of_le lo]
  omega

theorem sub (f : Nat → Nat) (x n y l : Nat) (le : x ≤ y) (hi : y+l ≤ x+n) :
    sumRange f y l ≤ sumRange f x n ∧
    (sumRange f y l = sumRange f x n →
      ∀ i, x ≤ i → i < x+n → f i ≠ 0 → y ≤ i ∧ i < y+l) := by
  have e := cat f x (y-x) (l+(x+n-(y+l)))
  rw [show y-x+(l+(x+n-(y+l)))=n by omega,Nat.add_sub_of_le le,cat] at e
  refine ⟨by omega,?_⟩
  intro eq i lo up nz
  by_cases left : i < y
  · have := contains f x (y-x) i lo (by omega)
    omega
  by_cases right : y+l ≤ i
  · have := contains f (y+l) (x+n-(y+l)) i right (by omega)
    omega
  omega

theorem dyadic_parity (a : Nat → Nat) (r m i : Nat) :
    sumRange (bit a r) i (2^m) % 2 = bit a (r+(2^m-1)) i := by
  induction m generalizing r i with
  | zero => simp [sumRange,bit]
  | succ m ih =>
    have pos : 0<2^m := Nat.pow_pos (by decide)
    rw [Nat.pow_succ,Nat.mul_two,cat, Nat.add_mod, ih, ih]
    rw [show r+(2^m+2^m-1)=r+(2^m-1)+2^m by omega]
    unfold bit
    rw [frobenius_jump]

theorem Track.cut {a p c r n} (h : Track a p c r n) (t k : Nat)
    (lo : r ≤ t) (hi : t+k ≤ r+n) : Track a p c t k :=
  ⟨fun i l u => h.1 i (by omega) (by omega),fun i l u => h.2 i (by omega) (by omega)⟩

theorem Track.span {a p c r n} (h : Track a p c r n) (u v : Nat)
    (l : r ≤ u) (b : u ≤ v) (e : v ≤ r+n) :
    p v ≤ p u ∧ p u+u ≤ p v+v := by
  induction b with
  | refl => omega
  | @step v hv ih =>
    have := ih (by omega)
    have := h.1 v (by omega) e
    change p (v+1) ≤ p u ∧ p u+u ≤ p (v+1)+(v+1)
    omega

theorem Track.pulses {a p c r n} (h : Track a p c r n) :
    0 < support a p r n := by
  have span := h.span r (r+n) (by omega) (by omega) (by omega)
  have odd : bit a r (p r) = 1 := h.2 r (by omega) (by omega)
  unfold support
  have := contains (bit a r) (p (r+n)) (n+1) (p r) (by omega) (by omega)
  omega

-- At dyadic time L the upper base is the XOR of two disjoint intervals.
-- Equality of support sizes precludes even a single cancelling pair.
theorem fold_support (a : Nat → Nat) (r x k m : Nat) (small : k<2^m) :
    let L := 2^m
    let s := sumRange (bit a r) x (L+k+1)
    let t := sumRange (bit a (r+L)) x (k+1)
    t ≤ s ∧ (t=s → ∀ i, x ≤ i → i≤x+k →
      bit a (r+L) i = bit a r i + bit a r (i+L)) := by
  intro L s t
  let f := bit a r
  let g := bit a (r+L)
  let e := fun i => f i + f (i+L) - g i
  have pair (i : Nat) : g i + e i = f i + f (i+L) := by
    have jump : g i = (f i + f (i+L))%2 := frobenius_jump a m r i
    unfold e
    omega
  have total (j : Nat) : sumRange g x j + sumRange e x j =
      sumRange f x j + sumRange f (x+L) j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have h := pair (x+j)
      rw [show x+j+L=x+L+j by omega] at h
      simp only [sumRange]
      omega
  have top := total (k+1)
  have left := (sub f x L x (k+1) (by omega) (by omega)).1
  have all : s = sumRange f x L + sumRange f (x+L) (k+1) := by
    unfold s
    rw [Nat.add_assoc,cat]
  change t + _ = _ at top
  refine ⟨by omega,?_⟩
  intro same i l u
  have := contains e x (k+1) i l (by omega)
  have := pair i
  change g i = f i + f (i+L)
  omega


theorem upper_rank (a p c : Nat → Nat) (r m k : Nat) (small : k < 2^m) :
    rank a p c (r+2^m) k ≤ rank a p c r (2^m+k) := by
  let L := 2^m
  let x := p (r+L+k)
  have f := fold_support a r x k m small
  have le : support a p (r+L) k ≤ support a p r (L+k) := by
    unfold support
    rw [← Nat.add_assoc]
    exact f.1
  have same (eq : support a p (r+L) k = support a p r (L+k)) :
      Edge a p c r (L+k) → Edge a p c (r+L) k := by
    have z := f.2 (by unfold support at eq; rw [← Nat.add_assoc] at eq; exact eq)
    unfold Edge
    rw [← Nat.add_assoc r L k]
    have l : bit a (r+L) x = bit a r x + bit a r (x+L) :=
      z x (by omega) (by omega)
    have u : bit a (r+L) (x+k) = bit a r (x+k) + bit a r (x+(L+k)) := by
      rw [show x+(L+k)=x+k+L by omega]
      exact z (x+k) (by omega) (by omega)
    have blo : bit a (r+L) x ≤ 1 := by unfold bit; omega
    have bhi : bit a (r+L) (x+k) ≤ 1 := by unfold bit; omega
    unfold x at *
    omega
  change rank a p c (r+L) k ≤ rank a p c r (L+k)
  unfold rank
  dsimp only
  split <;> split <;> try omega
  rename_i bad good
  apply Nat.le_of_not_gt
  intro large
  exact False.elim (bad ⟨by omega,same (by omega) good.2⟩)

def Straight (c : Nat → Nat) (b e : Nat) :=
  ∀ i, b ≤ i → i < e → c i = c (i+1)

-- The other endpoint of the L-step parity jump is just outside
-- the lower window. If no pulse was lost, the near endpoint is odd.
theorem lower_split {a p c r n} (h : Track a p c r n) (l : Nat) (fit : l+1 ≤ n)
    (jump : bit a r (p (r+l+1)) + bit a r (p (r+l+1)+(l+1)) = 1)
    (odd : support a p r l % 2 = 1) :
    rank a p c r l < rank a p c r n ∨
    (rank a p c r l ≤ rank a p c r n ∧ Straight c (r+l) (r+n)) := by
  let x := p (r+n)
  let y := p (r+l)
  let z := p (r+l+1)
  have s := h.span (r+l) (r+n) (by omega) (by omega) (by omega)
  have t := h.span (r+l+1) (r+n) (by omega) (by omega) (by omega)
  have move : y=z+c (r+l) ∧ c (r+l) ≤ 1 := h.1 (r+l) (by omega) (by omega)
  have span : x ≤ y ∧ y+l ≤ x+n := by unfold x y; omega
  have subword := sub (bit a r) x (n+1) y (l+1) span.1 (by omega)
  change support a p r l ≤ support a p r n ∧
    (support a p r l = support a p r n → _) at subword
  by_cases eq : support a p r l = support a p r n
  · have keep := subword.2 eq
    have zs : x ≤ z ∧ z+(l+1) ≤ x+n := by unfold x z; omega
    change bit a r z + bit a r (z+(l+1)) = 1 at jump
    have left := keep z zs.1 (by omega)
    have right := keep (z+(l+1)) (by omega) (by omega)
    have matched : Edge a p c r l := by
      change (c (r+l)=0 ∧ bit a r y=1) ∨ (c (r+l)=1 ∧ bit a r (y+l)=1)
      by_cases zero : c (r+l)=0
      · rw [show y=z by omega]
        exact Or.inl ⟨zero,by omega⟩
      · rw [show y+l=z+(l+1) by omega]
        exact Or.inr ⟨by omega,by omega⟩
    by_cases ed : Edge a p c r n
    · right
      refine ⟨by simp [rank,matched,ed,eq],?_⟩
      have lo := keep x (by omega) (by omega)
      have hi := keep (x+n) (by omega) (by omega)
      change (c (r+n)=0 ∧ bit a r x=1) ∨ (c (r+n)=1 ∧ bit a r (x+n)=1) at ed
      have pinned (i : Nat) (low : r+l≤i) (up : i≤r+n) : c i = c (r+n) := by
        by_cases last : i=r+n
        · rw [last]
        have a₁ := h.span (r+l) i (by omega) low up
        have a₂ := h.span (i+1) (r+n) (by omega) (by omega) (by omega)
        have a₃ := h.1 i (by omega) (by omega)
        unfold x y at *
        omega
      exact fun i low up => (pinned i low (by omega)).trans
        (pinned (i+1) (by omega) (by omega)).symm
    · have pos := (h.cut r l (by omega) (by omega)).pulses
      left
      simp only [rank,odd,matched,ed,and_true,and_false,ite_true,ite_false]
      omega
  · left
    unfold rank
    dsimp only
    split <;> split <;> omega

theorem branch {a p c r n} (h : Track a p c r n) (m : Nat) (fit : 2^m ≤ n) :
    rank a p c r (2^m-1) < rank a p c r n ∨
    (rank a p c r (2^m-1) ≤ rank a p c r n ∧ Straight c (r+(2^m-1)) (r+n)) := by
  have pos : 0<2^m := Nat.pow_pos (by decide)
  apply lower_split h _ (by omega)
  · rw [show r+(2^m-1)+1=r+2^m by omega, Nat.sub_add_cancel pos]
    have j := frobenius_jump a m r (p (r+2^m))
    have := h.2 (r+2^m) (by omega) (by omega)
    unfold bit
    omega
  · unfold support
    rw [Nat.sub_add_cancel pos,dyadic_parity]
    exact h.2 _ (by omega) (by omega)

end Conjecture.TurnSplit
