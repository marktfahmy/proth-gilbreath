import Conjecture.EastCompression
import Conjecture.BoundaryDensity

namespace Conjecture.EastCompression
open RootLyapunov

abbrev total (f : Nat → Nat) (n : Nat) := sumRange f 0 n

def rank (u : Nat → Nat) (s : Nat) := total u (s+1)

private theorem ascend (f : Nat → Nat) {j k : Nat} (h : j ≤ k) :
    total f j ≤ total f k := by
  induction k with
  | zero => rw [show j=0 by omega]; exact Nat.le_refl _
  | succ k ih =>
    by_cases h' : j=k+1
    · rw [h']; exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega)) (Nat.le_add_right ..)

theorem swap (f : Nat → Nat → Nat) (n m : Nat) :
    total (fun x => total (f x) m) n =
      total (fun y => total (fun x => f x y) n) m := by
  unfold total
  induction m with
  | zero =>
    simp only [sumRange]
    induction n with
    | zero => rfl
    | succ n ih => simp only [sumRange, ih, Nat.add_zero]
  | succ m ih => simp only [sumRange, sumRange_add, ih]

theorem scale (f : Nat → Nat) (c n : Nat) :
    total (fun s => c * f s) n = c * total f n := by
  induction n with
  | zero => simp [total, sumRange]
  | succ n ih =>
    unfold total at *
    simp only [sumRange, ih, Nat.mul_add]

theorem one (n : Nat) : total (fun _ => 1) n = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (·+1) ih

theorem point (f : Nat → Nat) {x n : Nat} (h : x < n) :
    f x ≤ total f n := by
  have a := ascend f h
  unfold total at *
  rw [sumRange, Nat.zero_add] at a
  omega

theorem mono (f g : Nat → Nat) (n : Nat)
    (h : ∀ j, j < n → f j ≤ g j) : total f n ≤ total g n :=
  sumRange_mono _ _ _ _ (by simpa using h)

private theorem slot (f : Nat → Nat) (x W n : Nat) (fit : x+W ≤ n)
    (h : ∀ j, x ≤ j → j < x+W → 0 < f j) :
    W ≤ total f n := by
  apply Nat.le_trans _ (ascend f fit)
  clear fit
  induction W with
  | zero => omega
  | succ W ih =>
    have := ih (fun j l u => h j l (by omega))
    have := h (x+W) (by omega) (by omega)
    unfold total at *
    rw [← Nat.add_assoc, sumRange, Nat.zero_add]
    omega

/-- Mass of f just to the left of s, in the order with unselected
sites deleted. Values of f on deleted sites also contribute. -/
def tube (u f : Nat → Nat) (N P s : Nat) :=
  total (fun x => if x ≤ s ∧ rank u s ≤ rank u x + P then f x else 0) N

private theorem fibers (u : Nat → Nat) (N P x : Nat) :
    total (fun s => if x ≤ s ∧ rank u s ≤ rank u x + P then u s else 0) N ≤
      u x + P := by
  have aux (n : Nat) :
      total (fun s => if x ≤ s ∧ rank u s ≤ rank u x + P then u s else 0) n ≤
        min (total u n - total u x) (u x + P) := by
    induction n with
    | zero => simp [total,sumRange]
    | succ n ih =>
      have bigger : total u n ≤ total u (n + 1) := ascend u (Nat.le_succ n)
      by_cases ok : x ≤ n ∧ rank u n ≤ rank u x + P
      · have ge := ascend u ok.1
        unfold total at *
        rw [sumRange, Nat.zero_add, ite_eq_left ok, sumRange, Nat.zero_add]
        unfold rank total at ok
        rw [sumRange,Nat.zero_add,sumRange,Nat.zero_add] at ok
        omega
      · unfold total at *
        rw [sumRange,Nat.zero_add,ite_eq_right ok]
        omega
  exact Nat.le_trans (aux N) (Nat.min_le_right ..)

private theorem overlap (u f : Nat → Nat) (N P : Nat)
    (unit : ∀ x, x < N → u x ≤ 1) :
    total (fun s => u s * tube u f N P s) N ≤ (P+1) * total f N := by
  simp only [tube, ← scale]
  rw [swap]
  apply mono
  intro x hx
  have b := Nat.mul_le_mul_right (f x)
    (Nat.le_trans (fibers u N P x) (show u x + P ≤ P+1 by have := unit x hx; omega))
  rw [Nat.mul_comm _ (f x), ← scale] at b
  apply Nat.le_trans _ b
  apply mono
  intro s _
  split <;> simp [Nat.mul_comm]


/-- Charge a wide interval only at its last W sites, in endpoint coordinates. -/
def Charges (a : Nat → Nat) (W N : Nat) (g : Nat → Nat → Nat) : Prop :=
  ∀ t e, e < N → Surviving a W t e → ∀ x, x ≤ e → e < x+W → 0 < g t x

def price (a : Nat → Nat) (W T j : Nat) := min T (W * (a j - 2) - T)

private theorem close (u : Nat → Nat) (x e : Nat) (le : x ≤ e)
    (unit : ∀ z, z ≤ e → u z ≤ 1) :
    rank u e ≤ rank u x + (e-x) := by
  induction e with
  | zero => rw [show x=0 by omega]; omega
  | succ e ih =>
    by_cases eq : x=e+1
    · rw [eq]; omega
    have prev := ih (by omega) (fun z hz => unit z (by omega))
    have := unit (e+1) (by omega)
    unfold rank total at *
    rw [sumRange,Nat.zero_add]
    omega

private theorem local_cost {a u F : Nat → Nat} {N W T s : Nat}
    {g : Nat → Nat → Nat} (wp : 0 < W) (bound : ∀ x, F x < W)
    (pos : ∀ j, j < N → 0 < a j)
    (unit : ∀ x, x < N → u x ≤ 1) (pay : Toll a (rank u) F N)
    (observed : Charges a W N g) (fit : s < N) (ts : 2*T ≤ s) (hot : 3 ≤ d a s 0) :
    T * W ≤ W * tube u (price a W T) N (W-1) s +
      total (fun t => tube u (g t) N (2*W-1) s) (2*T) := by
  let cost := fun t => tube u (g t) N (2*W-1) s
  let missed := fun t => if cost t < W then 1 else 0
  have clear (t e : Nat) (_ : t < s) (es : e ≤ 0+s) (band : Surviving a W t e)
      (paid : rank u (0+s)+F (d a s 0) ≤ rank u e+(W-1)) : missed t = 0 := by
    have len : W ≤ e+1 := by obtain ⟨i,r,h,l,_⟩ := band; omega
    have many : W ≤ cost t := by
      apply slot _ (e+1-W) W N (by omega)
      intro j l r
      have := close u j e (by omega) (fun z h => unit z (by omega))
      rw [ite_eq_left (show j ≤ s ∧ rank u s ≤ rank u j+(2*W-1) by
        rw [Nat.zero_add] at paid; omega)]
      exact observed t e (by omega) band j (by omega) (by omega)
    exact ite_eq_right (Nat.not_lt.mpr many)
  obtain ⟨j,_,ju,big,dist,lost⟩ := trace (P := W-1) wp (fun x => by have := bound x; omega)
    pos (i := 0) (s := s) (by omega) pay hot missed (fun t => by unfold missed; split <;> omega) clear
  have p : total missed (2*T) - T ≤ price a W T j := by
    have cap : total missed (2*T) ≤ 2*T := by
      conv => rhs; rw [← one (2*T)]
      exact mono _ _ _ (fun t _ => by unfold missed; split <;> omega)
    have sub := ascend missed ts
    have wq := Nat.mul_le_mul_left W hot
    have eq : W * (a j - 2) = W * a j - W * 2 := Nat.mul_sub ..
    rw [Nat.mul_succ] at lost
    refine Nat.le_min.mpr ⟨by omega,?_⟩
    unfold total at *
    rw [eq]
    omega
  have charge : total missed (2*T) - T ≤ tube u (price a W T) N (W-1) s := by
    rw [Nat.zero_add] at dist
    apply Nat.le_trans p
    unfold tube
    apply Nat.le_trans _ (point _ (show j < N by omega))
    rw [ite_eq_left (show j ≤ s ∧ rank u s ≤ rank u j + (W-1) by have := bound (a j); omega)]
    exact Nat.le_refl _
  have major := mono (fun _ => W * 1) (fun t => W * missed t + cost t) (2*T)
    (by intro t _; unfold missed; split <;> simp <;> omega)
  unfold total at major
  rw [sumRange_add] at major
  change total (fun _ => W * 1) (2*T) ≤ total (fun t => W * missed t) (2*T) + total cost (2*T) at major
  rw [scale, scale, one, Nat.mul_comm W (2*T), Nat.mul_assoc] at major
  have fee := Nat.mul_le_mul_left W charge
  rw [Nat.mul_sub,Nat.mul_comm W T] at fee
  unfold cost at major
  omega


/-- Count any selection of large tips with bounded displacement potential.
No injectivity of the map from tips to raw entries is needed. -/
theorem census {a u F : Nat → Nat} {N W T : Nat} {g : Nat → Nat → Nat}
    (wp : 0 < W) (bound : ∀ x, F x < W)
    (pos : ∀ j, j < N → 0 < a j)
    (unit : ∀ x, x < N → u x ≤ 1) (pay : Toll a (rank u) F N)
    (observed : Charges a W N g)
    (chosen : ∀ s, s < N → 0 < u s → 2*T ≤ s ∧ 3 ≤ d a s 0) :
    T * total u N ≤ W * total (price a W T) N +
      2 * total (fun t => total (g t) N) (2*T) := by
  let z := fun s => tube u (price a W T) N (W-1) s
  let f := fun s t => u s * tube u (g t) N (2*W-1) s
  have loc : total (fun s => (W*T) * u s) N ≤
      total (fun s => W * (u s * z s) + total (f s) (2*T)) N := by
    apply mono
    intro s fit
    by_cases e : u s=0
    · simp [e]
    have sel := chosen s fit (by omega)
    have h : u s = 1 := by have := unit s fit; omega
    have eq : total (f s) (2*T) = total (fun t => tube u (g t) N (2*W-1) s) (2*T) := by
      simp only [f,h,Nat.one_mul]
    rw [h,Nat.mul_one,Nat.one_mul,eq,Nat.mul_comm W T]
    exact local_cost wp bound pos unit pay observed fit sel.1 sel.2
  have raw : total (fun s => u s * z s) N ≤ W * total (price a W T) N := by
    have := overlap u (price a W T) N (W-1) unit
    rwa [show W-1+1=W by omega] at this
  have area : total (fun s => total (f s) (2*T)) N ≤
      2*W * total (fun t => total (g t) N) (2*T) := by
    rw [swap, ← scale]
    apply mono
    intro t _
    have := overlap u (g t) N (2*W-1) unit
    rwa [show 2*W-1+1=2*W by omega] at this
  have add (a b : Nat → Nat) :
      total (fun s => a s+b s) N = total a N + total b N := sumRange_add a b 0 N
  rw [scale,add,scale] at loc
  apply Nat.le_of_mul_le_mul_left _ wp
  rw [Nat.mul_add, ← Nat.mul_assoc W T, ← Nat.mul_assoc W 2, Nat.mul_comm W 2]
  exact Nat.le_trans loc (Nat.add_le_add (Nat.mul_le_mul_left W raw) area)

open BoundaryDensity

/-- Any site of a surviving two-valued interval may be marked.
The parameter is the product of the width and the surviving height. -/
def Exposed (a : Nat → Nat) (N L x : Nat) : Prop :=
  ∃ i s t, i+s < N ∧ t ≤ s ∧ i+t ≤ x ∧ x ≤ i+s ∧
    3 ≤ d a s i ∧ Level a i s t ∧
    L < (s+1-t) * d a s i

def credit (L k : Nat) := total (fun v => L/v) (min k (L+1))
def radius (L : Nat) := credit L (L+1) + 1

private theorem grow (L x y : Nat) (le : x ≤ y) : credit L x ≤ credit L y :=
  ascend _ (by omega)

private theorem price_step (L q : Nat) :
    credit L q + L/q ≤ credit L (q+1) := by
  by_cases le : q ≤ L
  · unfold credit total
    rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega), sumRange, Nat.zero_add]
    exact Nat.le_refl _
  rw [Nat.div_eq_of_lt (by omega), Nat.add_zero]
  exact grow L _ _ (by omega)

private theorem paid {a u : Nat → Nat} (N L : Nat)
    (unit : ∀ s, s < N → u s ≤ 1)
    (skip : ∀ s, Exposed a N L s → u s = 0) :
    Toll a (rank u) (credit L) N := by
  intro i s r y fit rs hot block yl yu rise
  have fee := Nat.le_trans (price_step L (d a s i)) (grow L _ (d a r y) rise)
  have dist : rank u (i+s) ≤ rank u (y+r)+L/(d a s i) := by
    by_cases small : (s-r) * d a s i ≤ L
    · have := (Nat.le_div_iff_mul_le (by omega : 0 < d a s i)).mpr small
      have := close u (y+r) (i+s) yu (fun x hx => unit x (by omega))
      omega
    have same (k : Nat) (lo : y+r ≤ k) (hi : k ≤ i+s) : rank u k = rank u (y+r) := by
      induction k with
      | zero => rw [show y+r=0 by omega]
      | succ k ih =>
        by_cases eq : y+r=k+1
        · rw [eq]
        have z := skip (k+1) ⟨i,s,r+1,fit,rs,by omega,hi,hot,block,by
          rw [show s+1-(r+1)=s-r by omega]
          omega⟩
        have := ih (by omega) (by omega)
        unfold rank total at *
        rw [sumRange,Nat.zero_add,z,Nat.add_zero]
        exact this
    rw [same _ yu (by omega)]
    exact Nat.le_add_right ..
  omega

private theorem base (L : Nat) : L < radius L := by
  by_cases p : L=0
  · unfold radius; omega
  have h := point (fun v => L/v) (show 1 < L+1 by omega)
  simp only [Nat.div_one] at h
  unfold radius credit
  rw [Nat.min_self]
  omega

/-- Finite exceptional-set estimate for the ordinary prime roots.
The mask b may overcount the exposed coordinates. -/
theorem prime_bound (N L T : Nat) (b : Nat → Nat)
    (mask : ∀ x, Exposed (d nthPrime 1) N L x → 0 < b x) :
    T * total failure N ≤ T * (2*T + 5 * total b N) +
      radius L * total (price (d nthPrime 1) (radius L) T) N := by
  let u := fun s => if 2*T ≤ s ∧ b s = 0 then failure s else 0
  have up (s : Nat) (_ : s < N) : u s ≤ 1 := by
    unfold u BoundaryDensity.failure
    split
    · split <;> omega
    omega
  have skip (x : Nat) (e : Exposed (d nthPrime 1) N L x) : u x = 0 := by
    have := mask x e
    exact ite_eq_right (by omega)
  have pos (j : Nat) (_ : j < N) : 0 < d nthPrime 1 j := by
    have := nthPrime_lt_succ j
    simp only [d,absDiff]
    omega
  have sel (s : Nat) (_ : s < N) (nz : 0 < u s) :
      2*T ≤ s ∧ 3 ≤ d (d nthPrime 1) s 0 := by
    rw [← d_restart,Nat.add_comm 1]
    have odd := prime_left_odd (k := s+1) (by omega)
    unfold u BoundaryDensity.failure at nz
    split at nz
    · split at nz <;> omega
    omega
  have pay := paid N L up skip
  have len := base L
  have obs : Charges (d nthPrime 1) (radius L) N (fun _ => b) := by
    rintro t e small ⟨i,s,eq,width,fit,hot,band⟩ x le near
    subst e
    apply mask
    refine ⟨i,s,t,small,fit,by omega,le,hot,band,?_⟩
    exact Nat.lt_of_lt_of_le (by omega : L < s+1-t)
      (Nat.le_mul_of_pos_right _ (by omega))
  have bound (x : Nat) : credit L x < radius L := by
    unfold radius
    exact Nat.lt_succ_of_le (ascend _ (by omega))
  have main := census (by omega) bound pos up pay obs sel
  have constant (t : Nat) : total (fun _ => total b N) t = t * total b N := by
    induction t with
    | zero => simp [total,sumRange]
    | succ m ih =>
      unfold total at *
      rw [sumRange, ih, Nat.succ_mul]
  rw [constant] at main
  have early (n : Nat) : total (fun s => if s < 2*T then 1 else 0) n ≤ min n (2*T) := by
    induction n with
    | zero => simp [total,sumRange]
    | succ n ih =>
      unfold total at *
      rw [sumRange,Nat.zero_add]
      split <;> omega
  have sum := mono failure (fun s => (if s < 2*T then 1 else 0) + b s + u s) N
    (by
      intro s _
      unfold u BoundaryDensity.failure
      split <;> split <;> split <;> omega)
  have add (a b : Nat → Nat) :
      total (fun s => a s+b s) N = total a N + total b N := sumRange_add a b 0 N
  rw [add,add] at sum
  have less : total failure N ≤ 2*T + total b N + total u N := by
    have := early N; omega
  have z := Nat.mul_le_mul_left T less
  rw [Nat.mul_add,Nat.mul_add T (2*T)] at z
  rw [Nat.mul_assoc 2 T] at main
  rw [Nat.mul_add T (2*T), Nat.mul_left_comm T 5]
  omega

def rare (N L T : Nat) :=
  total (fun j => if T < radius L * (d nthPrime 1 j - 2) then 1 else 0) N

/-- A single mask, on raw coordinates rather than spacetime. The other
two error terms are a time cutoff and a count of large ordinary gaps. -/
theorem prime_density
    (data : ∀ A : Nat, ∃ n, ∀ N, n ≤ N → ∃ L T, ∃ b : Nat → Nat,
      0 < T ∧ A*T ≤ N ∧ A*total b N ≤ N ∧ A*(radius L * rare N L T) ≤ N ∧
      ∀ x, Exposed (d nthPrime 1) N L x → 0 < b x) :
    ZeroMean failure := by
  intro B
  obtain ⟨n,g⟩ := data (8*B)
  refine ⟨n,fun N l => ?_⟩
  obtain ⟨L,T,b,t,early,sites,gaps,mask⟩ := g N l
  have cap : total (price (d nthPrime 1) (radius L) T) N ≤ T * rare N L T := by
    unfold rare
    rw [← scale]
    apply mono
    intro j _
    unfold price
    split <;> simp <;> omega
  have h := prime_bound N L T b mask
  have c := Nat.mul_le_mul_left (radius L) cap
  rw [Nat.mul_left_comm (radius L) T] at c
  have est : total failure N ≤ 2*T+5*total b N + radius L * rare N L T := by
    apply Nat.le_of_mul_le_mul_left _ t
    rw [Nat.mul_add]; omega
  have out := Nat.mul_le_mul_left B est
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm B 2,Nat.mul_left_comm B 5] at out
  rw [Nat.mul_assoc] at early sites gaps
  change B * total failure N ≤ N
  omega

end Conjecture.EastCompression
