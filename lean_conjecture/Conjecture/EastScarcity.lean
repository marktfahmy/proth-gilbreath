import Conjecture.EastCensus

namespace Conjecture.EastScarcity
open RootLyapunov EastCompression

def zeroAt (a : Nat → Nat) (x t : Nat) := if t ≤ x ∧ d a t (x-t) = 0 then 1 else 0

def zeros (a : Nat → Nat) (x : Nat) := total (zeroAt a x) (x+1)


/-- Endpoints m to e in the triangle above a two-valued interval. -/
def Painted (a : Nat → Nat) (b m e q : Nat) : Prop :=
  b ≤ m ∧ ∀ x t, m ≤ x → x ≤ e → b ≤ t → t+m ≤ b+x →
    d a t (x-t) = 0 ∨ d a t (x-t) = q

theorem paint {a : Nat → Nat} {i s b : Nat} (_fit : b ≤ s) (base : Level a i s b) :
    Painted a b (i+b) (i+s) (d a s i) := by
  refine ⟨by omega,?_⟩
  intro x t l u p k
  have lev : Level a i s t := by
    intro j lo hi
    have h := cone_cap (d a b) (t-b) j (d a s i)
      (fun v a b' => base v (by omega) (by omega))
    rwa [← d_restart,show b+(t-b)=t by omega] at h
  exact (binary (by omega : t ≤ s) lev).2 (x-t) (by omega) (by omega)

private theorem invert {a : Nat → Nat} {x t v : Nat} (n : Nat) (fit : t+n ≤ x)
    (constant : ∀ r, t ≤ r → r ≤ t+n → d a r (x-r) = v)
    (cap : ∀ y r, y ≤ x → x ≤ y+n → t ≤ r → r+x ≤ t+y+n →
      v = 0 ∨ d a r (y-r) ≤ v) :
    n = 0 ∨ d a t (x-t-n) = 0 := by
  induction n generalizing x v with
  | zero => exact Or.inl rfl
  | succ n ih =>
    have first (r : Nat) (l : t ≤ r) (u : r ≤ t+n) : d a r (x-1-r) = 0 := by
      have p := constant r l (by omega)
      have w := constant (r+1) (by omega) (by omega)
      have small := cap (x-1) r (by omega) (by omega) l (by omega)
      rw [d,show x-(r+1)=x-1-r by omega,show x-1-r+1=x-r by omega,absDiff] at w
      omega
    right
    rcases ih (x:=x-1) (v:=0) (by omega) first (fun _ _ _ _ _ _ => Or.inl rfl) with eq|w
    · rw [show x-t-(n+1) = x-1-t by omega]; exact first t (by omega) (by omega)
    · rwa [show x-t-(n+1)=x-1-t-n by omega]


/-- A positive entry in the earlier edge forces a zero among a short
specified segment of the later edge. -/
theorem pair {a : Nat → Nat} {b m e q x y : Nat}
    (col : Painted a b m e q) (lo : m ≤ x) (lt : x < y) (hi : y ≤ e) :
    x-m+1 ≤ zeros a x + (y-x+1)*zeros a y := by
  let w := fun k => 1 - zeroAt a x (b+k)
  have upper : total w (x-m+1) ≤ (y-x+1)*zeros a y := by
    unfold zeros
    rw [← scale]
    apply Persistence.cover 0 _ 0 _ _ w (fun k r =>
      b+k ≤ r ∧ r ≤ b+k+(y-x) ∧ 0 < zeroAt a y r)
    · intro k _ _
      unfold w; omega
    · intro k _ h p
      apply Classical.byContradiction; intro no
      have bm := col.1
      have const (r : Nat) (l : b+k ≤ r) (u : r ≤ b+k+(y-x)) :
          d a r (y-r) = q := by
        exact (col.2 y r (by omega) hi (by omega) (by omega)).resolve_left fun eq =>
          no ⟨r,by omega,by omega,l,u,by unfold zeroAt; rw [ite_eq_left ⟨by omega,eq⟩]; omega⟩
      have cap (z r : Nat) (l : z ≤ y) (u : y ≤ z+(y-x)) (p : b+k ≤ r)
          (a' : r+y ≤ b+k+z+(y-x)) : q = 0 ∨ d a r (z-r) ≤ q := by
        have := col.2 z r (by omega) (by omega) (by omega) (by omega)
        omega
      have v := invert (y-x) (by omega) const cap
      rw [show y-(b+k)-(y-x) = x-(b+k) by omega] at v
      unfold w zeroAt at p
      split at p <;> omega
    · intro j _ _ r s _ _ _ _ _ l h
      have up := l.2.1
      have low := h.1
      have mul := Nat.mul_le_mul_left (y-x+1) h.2.2
      rw [Nat.mul_one] at mul
      omega
  have lower (k : Nat) (h : b+k ≤ x+1) :
      k ≤ total w k + total (zeroAt a x) (b+k) := by
    induction k with
    | zero => omega
    | succ k ih =>
      have prev := ih (by omega)
      have z : w k + zeroAt a x (b+k) ≥ 1 := by unfold w; omega
      unfold total at *
      rw [← Nat.add_assoc b k 1]
      simp only [sumRange,Nat.zero_add]
      omega
  have bm := col.1
  have bound := lower (x-m+1) (by omega)
  have mono (k : Nat) (h : k ≤ x+1) : total (zeroAt a x) k ≤ zeros a x := by
    suffices p : ∀ n, k ≤ n → total (zeroAt a x) k ≤ total (zeroAt a x) n from p _ h
    intro n
    induction n with
    | zero => intro u; rw [show k=0 by omega]; exact Nat.le_refl _
    | succ n ih =>
      intro u
      by_cases e' : k=n+1
      · rw [e']; exact Nat.le_refl _
      exact Nat.le_trans (ih (by omega)) (Nat.le_add_right ..)
  have := mono (b+(x-m+1)) (by omega)
  omega


def Close (a u : Nat → Nat) (D K : Nat) : Prop :=
  (∀ y, u y ≤ 1) ∧ ∀ y, 0 < u y → zeros a y ≤ K ∧
    ∃ x, x < y ∧ y ≤ x+D ∧ zeros a x ≤ K

def span (D K : Nat) := D+K+(D+1)*K

private theorem ascent (f : Nat → Nat) {m n : Nat} (le : m ≤ n) : total f m ≤ total f n := by
  induction n with
  | zero => rw [show m=0 by omega]; exact Nat.le_refl _
  | succ n ih =>
    by_cases e' : m=n+1
    · rw [e']; exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega)) (Nat.le_add_right ..)

theorem strip {a u : Nat → Nat} {D K i s b : Nat}
    (marked : Close a u D K) (fit : b ≤ s) (cap : Level a i s b) :
    total u (i+s+1) ≤ total u (i+b) + span D K := by
  have left (y : Nat) (l : i+b ≤ y) (h : y ≤ i+s) (p : 0 < u y) :
      y+1 ≤ i+b+span D K := by
    obtain ⟨ky,x,lt,near,kx⟩ := marked.2 y p
    unfold span
    by_cases w : i+b ≤ x
    · have mass := pair (paint fit cap) w lt h
      have := Nat.mul_le_mul (by omega : y-x+1 ≤ D+1) ky
      omega
    omega
  suffices est : ∀ n, n ≤ i+s+1 →
      total u n ≤ total u (i+b) + min (n-(i+b)) (span D K) by
    have := est (i+s+1) (Nat.le_refl _)
    omega
  intro n
  induction n with
  | zero => simp [total,sumRange]
  | succ n ih =>
    intro l
    by_cases eq : n < i+b
    · have := ascent u (by omega : n+1 ≤ i+b)
      omega
    have old := ih (by omega)
    have up := marked.1 n
    unfold total at *
    rw [sumRange,Nat.zero_add]
    by_cases pos : 0 < u n
    · have := left n (by omega) (by omega) pos
      omega
    omega

/-- A positive tip pays for all the depths of the trace with one
gap. Its projection contains the raw payer. -/
theorem trace {a u : Nat → Nat} {D K : Nat} (marked : Close a u D K)
    (pos : ∀ j, 0 < a j) (s i : Nat) (hot : 0 < d a s i) :
    ∃ l j, l ≤ j ∧ j ≤ i+s ∧ d a s i ≤ a j ∧
      s+1 ≤ (i+s+1-l)*(a j+1-d a s i) ∧
      total u (i+s+1) ≤ total u l + span D K * (a j+1-d a s i) := by
  induction s using Nat.strongRecOn generalizing i with
  | ind s ih =>
    have top : Level a i s s := by
      intro j p q
      rw [show j=i by omega]; exact Nat.le_refl _
    obtain ⟨b,lev,first⟩ := least_nat_witness (P:=Level a i s) ⟨s,top⟩
    have bs := first s top
    have cost := strip marked bs lev
    cases b with
    | zero =>
      have eq : a (i+s) = d a s i := by
        have h := (binary bs lev).2 (i+s) (by omega) (by omega)
        rw [d] at h
        exact h.resolve_left (Nat.ne_of_gt (pos _))
      change total u (i+s+1) ≤ total u i + span D K at cost
      refine ⟨i,i+s,by omega,by omega,by omega,?_⟩
      rw [show a (i+s)+1-d a s i=1 by omega,Nat.mul_one,Nat.mul_one]
      omega
    | succ b =>
      have hit : ∃ y, i ≤ y ∧ y+b ≤ i+s ∧ d a s i < d a b y := by
        apply Classical.byContradiction; intro no
        have := first b (fun j l r => Nat.le_of_not_gt fun gt => no ⟨j,l,r,gt⟩)
        omega
      obtain ⟨y,yl,yu,rise⟩ := hit
      obtain ⟨m,j,l,r,up,len,pay⟩ := ih b bs y (by omega)
      let z := min m (i+(b+1))
      refine ⟨z,j,by unfold z; omega,by omega,by omega,?_,?_⟩
      · have mul := Nat.mul_le_mul
          (by unfold z; omega : y+b+1-m ≤ i+s+1-z)
          (Nat.le_refl (a j+1-d a b y))
        have inc := Nat.mul_le_mul_left (i+s+1-z)
          (by omega : a j+1-d a b y+1 ≤ a j+1-d a s i)
        rw [Nat.mul_succ] at inc
        unfold z at *
        omega
      · have inc := Nat.mul_le_mul_left (span D K)
          (by omega : a j+1-d a b y+1 ≤ a j+1-d a s i)
        rw [Nat.mul_succ] at inc
        have next := ascent u (by omega : i+(b+1) ≤ y+b+1)
        unfold z
        rcases Nat.le_total m (i+(b+1)) with l|l
        · rw [Nat.min_eq_left l]
          omega
        · rw [Nat.min_eq_right l]
          omega


def heavy (a : Nat → Nat) (A j : Nat) := if A < a j then a j else 0

/-- Count the marked endpoints by removing a whole rightmost interval
at each step. This avoids an overlap factor for large raw gaps. -/
theorem count {a u : Nat → Nat} {D K : Nat} (marked : Close a u D K)
    (pos : ∀ j, 0 < a j) (roots : ∀ j, 0 < d a j 0) (A V N : Nat) :
    V * total u N ≤ V*(A*V) + N*(span D K*A) + V*(span D K)*total (heavy a A) N := by
  have trivial (n : Nat) : total u n ≤ n := by
    conv => rhs; rw [← one n]
    exact mono _ _ _ (fun j _ => marked.1 j)
  induction N using Nat.strongRecOn with
  | ind n ih =>
    by_cases early : n ≤ A*V
    · have p := Nat.mul_le_mul_left V (Nat.le_trans (trivial n) early)
      omega
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨l,j,lj,ju,hot,width,cost⟩ := trace marked pos n 0 (roots n)
      have rt := roots n
      rw [Nat.zero_add] at ju width cost
      have old := ih l (by omega)
      have pay := Nat.mul_le_mul_left V cost
      rw [Nat.mul_add, ← Nat.mul_assoc] at pay
      by_cases small : a j ≤ A
      · have fit := Nat.mul_le_mul_left (n+1-l)
          (by omega : a j+1-d a n 0 ≤ A)
        have len : l+V ≤ n+1 := by
          by_cases e : n+1-l < V
          · have w := Nat.mul_le_mul_right A (Nat.le_of_lt e)
            rw [Nat.mul_comm A V] at early
            omega
          omega
        have available := Nat.mul_le_mul_right (span D K*A) len
        rw [Nat.add_mul,← Nat.mul_assoc V] at available
        have enough := Nat.mul_le_mul_left (V * span D K)
          (by omega : a j+1-d a n 0 ≤ A)
        have tail := Nat.mul_le_mul_left (V*span D K)
          (ascent (heavy a A) (by omega : l ≤ n+1))
        omega
      have mass : total (heavy a A) l + a j ≤ total (heavy a A) (n+1) := by
        have left := ascent (heavy a A) lj
        have right := ascent (heavy a A) (by omega : j+1 ≤ n+1)
        have eq : total (heavy a A) (j+1) = total (heavy a A) j + a j := by
          unfold total
          rw [sumRange,Nat.zero_add,show heavy a A j = a j from ite_eq_left (by omega)]
        omega
      have upper := Nat.mul_le_mul_left (V*span D K) mass
      rw [Nat.mul_add] at upper
      have move := Nat.mul_le_mul_right (span D K*A) (by omega : l ≤ n+1)
      have cap := Nat.mul_le_mul_left (V*span D K)
        (by omega : a j+1-d a n 0 ≤ a j)
      omega


def few (a : Nat → Nat) (K y : Nat) := if zeros a y ≤ K then 1 else 0

private theorem separate (f : Nat → Nat) (D N : Nat) (dp : 0 < D)
    (cap : ∀ x, f x ≤ 1)
    (sep : ∀ x y, x < y → 0 < f x → 0 < f y → x+D < y) :
    total f N ≤ N/D+1 := by
  have byBin : total f N ≤ total (fun _ => 1) (N/D+1) := by
    apply Persistence.cover 0 N 0 (N/D+1) _ _ (fun x j => x/D = j)
    · intro x _ _; exact cap x
    · intro x _ l _
      have := Nat.div_le_div_right (c:=D) (by omega : x ≤ N)
      exact ⟨x/D,Nat.zero_le _,by omega,rfl⟩
    · intro j _ _ x y _ l _ px py a b
      have w := Nat.div_mul_le_self x D
      have eq := Nat.div_add_mod y D
      rw [a] at w
      rw [Nat.mul_comm D,b] at eq
      have m := Nat.mod_lt y dp
      by_cases eq : x=y
      · omega
      have := sep x y (by omega) px py
      omega
  rwa [one] at byBin

/-- Finite prime estimate. The only arithmetic quantities remaining
are the sum of gaps over a threshold and the number of rows. -/
theorem prime_bound (N K A V D : Nat) (dp : 0 < D) :
    V * total (few (d nthPrime 1) K) N ≤
      V*(N/D+1) + V*(A*V) + N*(span D K*A) +
        V*(span D K)*total (heavy (d nthPrime 1) A) N := by
  classical
  let a := d nthPrime 1
  let prev := fun y => ∃ x, x < y ∧ y ≤ x+D ∧ zeros a x ≤ K
  let u := fun y => if prev y then few a K y else 0
  let f := fun y => if prev y then 0 else few a K y
  have split' : total (few a K) N = total u N + total f N := by
    unfold total
    rw [← sumRange_add]
    have eq : (fun y => u y+f y) = few a K := by
      funext y; unfold u f; split <;> simp
    rw [eq]
  have cap (y : Nat) : few a K y ≤ 1 := by unfold few; split <;> omega
  have near : Close a u D K := by
    constructor
    · intro y; have := cap y; unfold u; split <;> omega
    · intro y p
      unfold u few at p
      split at p
      · next g => split at p <;> first | exact ⟨by assumption,g⟩ | omega
      omega
  have pos (j : Nat) : 0 < a j := by
    have := nthPrime_lt_succ j
    unfold a
    simp only [d,absDiff]
    omega
  have hot (j : Nat) : 0 < d a j 0 := by
    unfold a
    rw [← d_restart,Nat.add_comm 1]
    have := prime_left_odd (k:=j+1) (by omega)
    omega
  have bound := count near pos hot A V N
  have lone (j : Nat) (p : 0 < f j) : ¬prev j ∧ zeros a j ≤ K := by
    unfold f few at p
    split at p
    · omega
    split at p <;> first | exact ⟨by assumption,by assumption⟩ | omega
  have sep (x y : Nat) (l : x < y) (p : 0 < f x) (q : 0 < f y) : x+D < y :=
    Nat.lt_of_not_ge (fun h => (lone y q).1 ⟨x,l,h,(lone x p).2⟩)
  have other := Nat.mul_le_mul_left V (separate f D N dp
    (fun y => by have := cap y; unfold f; split <;> omega) sep)
  change V * total (few a K) N ≤ _ + V * span D K * total (heavy a A) N
  rw [split',Nat.mul_add]
  omega

end Conjecture.EastScarcity
