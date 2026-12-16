import Conjecture.EastCensus

namespace Conjecture.EastPlateau
open RootLyapunov EastCompression

/-- One row of a cone clipped at a fixed left endpoint u. -/
private def Slice (a : Nat → Nat) (i r u v q : Nat) : Prop :=
  (∃ j, i ≤ j ∧ u ≤ j+r ∧ j+r ≤ v ∧ d a r j = q) ∧
    ∀ j, i ≤ j → u ≤ j+r → j+r ≤ v → d a r j = 0 ∨ d a r j = q

private theorem peel {a : Nat → Nat} {i r u v q : Nat}
    (cap : ∀ j, u ≤ j+r → j+r ≤ v → d a r j ≤ q)
    (row : Slice a i (r+1) u v q)
    (hit : ∃ j, i ≤ j ∧ u ≤ j+r ∧ j+r ≤ v ∧ d a r j = q) :
    Slice a i r u v q := by
  refine ⟨hit,?_⟩
  obtain ⟨z,iz,l,h,f⟩ := hit
  let j := max i (u-r)
  have m : j ≤ z := by unfold j; omega
  have eq := extremal_chain (d a r) (v-r-j) j q
    (fun x p y => cap x (by unfold j at *; omega) (by omega))
    (fun x p y => row.2 x (by unfold j at *; omega) (by unfold j at *; omega) (by omega))
  have atj := (eq z m (by omega)).mp (Or.inr f)
  intro k ik a b
  exact (eq k (by unfold j; omega) (by omega)).mpr atj

private theorem start {a : Nat → Nat} {t i s r u v q : Nat}
    (tr : t ≤ r) (rs : r ≤ s)
    (cap : ∀ b j, t ≤ b → u ≤ j+b → j+b ≤ v → d a b j ≤ q)
    (low : ∀ j, u < j+t → j+t ≤ v → d a t j < q)
    (row : Slice a i r u v q) :
    ∃ b z, t ≤ b ∧ b ≤ s ∧ i ≤ z ∧ z+b = u ∧ d a b z = q ∧
      ∀ j, z < j → j+b ≤ v → d a b j = 0 := by
  have stop {r : Nat} (tr : t ≤ r) (rs : r ≤ s) (row : Slice a i r u v q) (quiet : ∀ j, i ≤ j → u < j+r → j+r ≤ v → d a r j < q) :
      ∃ b z, t ≤ b ∧ b ≤ s ∧ i ≤ z ∧ z+b = u ∧ d a b z = q ∧
        ∀ j, z < j → j+b ≤ v → d a b j = 0 := by
    obtain ⟨z,l,h,w,eq⟩ := row.1
    have edge : z+r=u := by
      apply Classical.byContradiction; intro bad
      have := quiet z l (by omega) w
      omega
    refine ⟨r,z,tr,rs,l,edge,eq,?_⟩
    intro j p b
    have bits := row.2 j (by omega) (by omega) b
    have := quiet j (by omega) (by omega) b
    omega
  induction r with
  | zero =>
    apply stop tr rs row
    rw [show t=0 by omega] at low
    exact fun j _ => low j
  | succ r ih =>
    by_cases e : t=r+1
    · apply stop tr rs row
      rw [e] at low
      exact fun j _ => low j
    by_cases hit : ∃ j, i ≤ j ∧ u ≤ j+r ∧ j+r ≤ v ∧ d a r j = q
    · exact ih (by omega) (by omega) (peel (fun j => cap r j (by omega)) row hit)
    apply stop tr rs row
    intro j l h w
    have small (x : Nat) (p : i ≤ x) (a' : u ≤ x+r) (b : x+r ≤ v) : d a r x < q := by
      have := cap r x (by omega) a' b
      exact Nat.lt_of_le_of_ne this (fun eq => hit ⟨x,p,a',b,eq⟩)
    have left := small j l (by omega) (by omega)
    have right := small (j+1) (by omega) (by omega) (by omega)
    simp only [d, absDiff]
    omega


/-- In a capped interval without a new seed, a value q at the far end
forces a q at the near end and a horizontal run of zeros after it. -/
theorem plateau {a : Nat → Nat} {t s i u v q : Nat}
    (ts : t ≤ s) (uv : u ≤ v) (right : i+s=v) (hit : d a s i = q)
    (cap : ∀ b j, t ≤ b → u ≤ j+b → j+b ≤ v → d a b j ≤ q)
    (low : ∀ j, u < j+t → j+t ≤ v → d a t j < q) :
    ∃ b z, t ≤ b ∧ b ≤ s ∧ i ≤ z ∧ z+b = u ∧ d a b z = q ∧
      ∀ j, z < j → j+b ≤ v → d a b j = 0 := by
  apply start ts (Nat.le_refl _) cap low
  refine ⟨⟨i,Nat.le_refl _,by omega,by omega,hit⟩,?_⟩
  intro j l _ w
  rw [show j=i by omega]
  exact Or.inr hit

/-- The diagonal maximum starting at the chosen row.
The first coordinate of this edge is the entry in column k of row t. -/
def peak (a : Nat → Nat) (t k : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (d a t k) (fun r old => max old (d a (t+(r+1)) (k-(r+1)))) k

private theorem characterize (a : Nat → Nat) (t k : Nat) :
    (∃ r j, t ≤ r ∧ j+r = k+t ∧ d a r j = peak a t k) ∧
    (∀ r j, t ≤ r → j+r = k+t → d a r j ≤ peak a t k) := by
  let h : Nat → Nat := fun (m : Nat) => Nat.rec (motive := fun _ => Nat) (d a t k)
    (fun r old => max old (d a (t+(r+1)) (k-(r+1)))) m
  suffices key : ∀ m, m ≤ k →
      (∃ r j, t ≤ r ∧ r ≤ t+m ∧ j+r = k+t ∧ d a r j = h m) ∧
      (∀ r j, t ≤ r → r ≤ t+m → j+r = k+t → d a r j ≤ h m) by
    obtain ⟨⟨r,j,l,_,e,p⟩,up⟩ := key k (Nat.le_refl _)
    exact ⟨⟨r,j,l,e,p⟩,fun r j l e => up r j l (by omega) e⟩
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨⟨t,k,by omega,by omega,rfl,rfl⟩,?_⟩
    intro r j l u e
    rw [show r=t by omega,show j=k by omega]
    exact Nat.le_refl _
  | succ m ih =>
    intro l
    obtain ⟨⟨r,j,p,b,e,f⟩,up⟩ := ih (by omega)
    rw [show h (m+1)=max (h m) (d a (t+(m+1)) (k-(m+1))) by rfl]
    constructor
    · rcases Nat.le_total (h m) (d a (t+(m+1)) (k-(m+1))) with le|le
      · exact ⟨t+(m+1),k-(m+1),by omega,by omega,by omega,by omega⟩
      · exact ⟨r,j,p,by omega,e,by omega⟩
    · intro s i a b x
      by_cases w : s ≤ t+m
      · have := up s i a w x
        omega
      rw [show s=t+(m+1) by omega, show i=k-(m+1) by omega]
      omega

theorem transition (a : Nat → Nat) (t k : Nat) :
    peak a t (k+1) ≤ max (peak a t k) (d a t (k+1)) := by
  have key (l : Nat) (s : Nat) (eq : s=t+l) (i : Nat) (e : i+s=k+1+t) :
      d a s i ≤ max (peak a t k) (d a t (k+1)) := by
    induction l generalizing s i with
    | zero =>
      rw [show s=t by omega,show i=k+1 by omega]
      omega
    | succ l ih =>
      cases s with
      | zero => omega
      | succ s =>
        have g := ih s (by omega) (i+1) (by omega)
        have f := (characterize a t k).2 s i (by omega) (by omega)
        rw [d,absDiff]
        omega
  obtain ⟨s,i,l,e,p⟩ := (characterize a t (k+1)).1
  rw [← p]
  exact key (s-t) s (by omega) i e


def pulse (a : Nat → Nat) (t k : Nat) :=
  if 3 ≤ d a t k ∨ (0 < k ∧ 3 ≤ peak a t k ∧ peak a t k < peak a t (k-1))
    then 1 else 0

def input (a : Nat → Nat) (t j : Nat) := d a t j - 2

private theorem initial (a : Nat → Nat) (t : Nat) : peak a t 0 = d a t 0 := rfl

/-- Each entry of height h above two may start or pay for at most
h-2 new high plateaus, including falls to smaller heights. -/
theorem budget (a : Nat → Nat) (t n : Nat) :
    total (pulse a t) n ≤ total (input a t) n := by
  suffices p : ∀ k, total (pulse a t) (k+1) + (peak a t k - 3) ≤ total (input a t) (k+1) by
    cases n with
    | zero => exact Nat.le_refl _
    | succ n => have := p n; omega
  intro k
  induction k with
  | zero =>
    simp only [total,sumRange,Nat.zero_add,pulse,initial,input]
    split <;> omega
  | succ k ih =>
    have rise := transition a t k
    have pay : pulse a t (k+1) + (peak a t (k+1) - 3) ≤
        (peak a t k - 3) + input a t (k+1) := by
      unfold pulse input
      rw [Nat.add_sub_cancel]
      split <;> omega
    unfold total at *
    conv => rhs; rw [sumRange,Nat.zero_add]
    rw [sumRange,Nat.zero_add]
    omega

/-- A high endpoint with no recent seed or peak drop has D consecutive
zeros on its edge followed by its actual maximum. -/
theorem gap {a : Nat → Nat} {t k D : Nat} (hot : 3 ≤ peak a t k)
    (none : ∀ j, j ≤ k → k < j+D → pulse a t j = 0) :
    ∃ s, t+D ≤ s ∧ s ≤ k+t ∧ d a s (k+t-s) = peak a t k ∧
      (∀ r, t ≤ r → r < s → d a r (k+t-r) < peak a t k) ∧
      ∀ r, s ≤ r+D → r < s → d a r (k+t-r) = 0 := by
  have back (j : Nat) (p : j ≤ k) (h : k ≤ j+D) : peak a t j = peak a t k := by
    suffices all : ∀ n x, x+n=k → n ≤ D → peak a t x = peak a t k by
      exact all (k-j) j (by omega) (by omega)
    intro n
    induction n with
    | zero => intro x e _; rw [show x=k by omega]
    | succ n ih =>
      intro x e l
      have v := ih (x+1) (by omega) (by omega)
      have f := none (x+1) (by omega) (by omega)
      have tr := transition a t x
      unfold pulse at f
      rw [Nat.add_sub_cancel] at f
      split at f <;> omega
  have fit : D ≤ k := by
    apply Classical.byContradiction; intro no
    have b := back 0 (by omega) (by omega)
    have h := none 0 (by omega) (by omega)
    rw [initial] at b
    unfold pulse at h
    split at h <;> omega
  obtain ⟨s,⟨i,ts,right,hit⟩,first⟩ := least_nat_witness
    (P:=fun s => ∃ i, t ≤ s ∧ i+s=k+t ∧ d a s i = peak a t k) (characterize a t k).1
  have cap (r j : Nat) (l : t ≤ r) (u : k+t-D ≤ j+r) (v : j+r ≤ k+t) :
      d a r j ≤ peak a t k := by
    have e := back (j+r-t) (by omega) (by omega)
    rw [← e]
    exact (characterize a t (j+r-t)).2 r j l (by omega)
  have low (j : Nat) (l : k+t-D < j+t) (r : j+t ≤ k+t) :
      d a t j < peak a t k := by
    have w := none j (by omega) (by omega)
    unfold pulse at w
    split at w <;> omega
  obtain ⟨b,z,tb,_,iz,e,big,zeros⟩ := plateau ts (by omega) right hit cap low
  have prop (r : Nat) (l : b ≤ r) (u : z+r ≤ k+t) :
      d a r z = peak a t k ∧ ∀ j, z < j → j+r ≤ k+t → d a r j = 0 := by
    induction r with
    | zero => have eq : b=0 := by omega
              subst b; exact ⟨big,zeros⟩
    | succ r ih =>
      by_cases eq : b=r+1
      · subst b; exact ⟨big,zeros⟩
      obtain ⟨w,m⟩ := ih (by omega) (by omega)
      constructor
      · rw [d,w,m (z+1) (by omega) (by omega)]
        simp [absDiff]
      · intro j l h
        rw [d,m j l (by omega),m (j+1) (by omega) (by omega)]
        rfl
  have fresh := first (k+t-z) ⟨z,by omega,by omega,(prop _ (by omega) (by omega)).1⟩
  refine ⟨k+t-z,by omega,by omega,?_,?_,?_⟩
  · rw [show k+t-(k+t-z)=z by omega]
    exact (prop _ (by omega) (by omega)).1
  · intro r l h
    have p := (characterize a t k).2 r (k+t-r) l (by omega)
    exact Nat.lt_of_le_of_ne p (fun eq => (Nat.not_le.mpr (by omega : r < s))
      (first r ⟨k+t-r,l,by omega,eq⟩))
  · intro r l h
    exact (prop r (by omega) (by omega)).2 (k+t-r) (by omega) (by omega)


/-- The first maximum on this edge is preceded by D consecutive zeros. -/
def Delayed (a : Nat → Nat) (t D k : Nat) : Prop :=
  3 ≤ peak a t k ∧
  ∃ s, t+D ≤ s ∧ s ≤ k+t ∧ d a s (k+t-s) = peak a t k ∧
      (∀ r, t ≤ r → r < s → d a r (k+t-r) < peak a t k) ∧
      ∀ r, s ≤ r+D → r < s → d a r (k+t-r) = 0

def high (a : Nat → Nat) (t k : Nat) := if 3 ≤ peak a t k then 1 else 0

theorem census (a : Nat → Nat) (t n D : Nat) (mask : Nat → Nat)
    (marked : ∀ k, k < n → Delayed a t D k → 0 < mask k) :
    total (high a t) n ≤ total mask n + D * total (input a t) n := by
  let w := fun k => high a t k - mask k
  let rel := fun k j => j ≤ k ∧ k < j+D ∧ 0 < pulse a t j
  have bound : total w n ≤ D * total (pulse a t) n := by
    rw [← scale]
    apply Persistence.cover 0 n 0 n _ w rel
    · intro x _ _
      unfold w high
      split <;> omega
    · intro k _ u p
      apply Classical.byContradiction; intro no
      have hot : 3 ≤ peak a t k := by unfold w high at p; split at p <;> omega
      have silent (j : Nat) (l : j ≤ k) (r : k < j+D) : pulse a t j = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro gt
        exact no ⟨j,by omega,by omega,l,r,gt⟩
      have m := marked k (by omega) ⟨hot,gap hot silent⟩
      unfold w high at p
      split at p <;> omega
    · intro j _ _ x z _ _ _ _ _ p q
      have l := p.1
      have r := q.2.1
      have := Nat.mul_le_mul_left D q.2.2
      rw [Nat.mul_one] at this
      omega
  have comb := mono (high a t) (fun k => mask k + w k) n
    (fun _ _ => by unfold w; omega)
  have := Nat.mul_le_mul_left D (budget a t n)
  unfold total at *
  rw [sumRange_add] at comb
  omega

open BoundaryDensity

theorem prime_bound (N t D : Nat) (mask : Nat → Nat)
    (marked : ∀ k, k < N-t → Delayed (d nthPrime 1) t D k → 0 < mask k) :
    total failure N ≤ t + total mask (N-t) + D * total (input (d nthPrime 1) t) (N-t) := by
  have early (x : Nat) : total failure x ≤ x := by
    induction x with
    | zero => exact Nat.le_refl _
    | succ x ih =>
      unfold total at *
      rw [sumRange]
      have b : failure (0+x) ≤ 1 := by unfold BoundaryDensity.failure; split <;> omega
      omega
  by_cases l : N ≤ t
  · have := early N; omega
  have later (k : Nat) : total failure (t+k) ≤ t + total (high (d nthPrime 1) t) k := by
    induction k with
    | zero => simpa [total,sumRange] using early t
    | succ k ih =>
      have low := (characterize (d nthPrime 1) t k).2 (t+k) 0 (by omega) (by omega)
      rw [← d_restart,Nat.add_comm 1] at low
      have odd := prime_left_odd (k:=t+k+1) (by omega)
      have h : failure (t+k) ≤ high (d nthPrime 1) t k := by
        unfold BoundaryDensity.failure high
        split <;> split <;> omega
      unfold total at *
      rw [← Nat.add_assoc t k 1,sumRange,Nat.zero_add,sumRange,Nat.zero_add]
      omega
  have b := later (N-t)
  rw [Nat.add_sub_of_le (by omega : t ≤ N)] at b
  have := census _ t (N-t) D mask marked
  omega

end Conjecture.EastPlateau
