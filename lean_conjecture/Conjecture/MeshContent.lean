import Conjecture.PathEnergy
import Conjecture.SingleAncestor

namespace Conjecture.MeshContent

open RootLyapunov GreedyFootprint RecordLoss

/-- Every interval receives at least its length less a fixed discrepancy. -/
def Mesh (w : Nat → Nat) (D : Nat) : Prop :=
  ∀ a n, n - D ≤ sumRange w a n

/-- A block of L entries starting at i may be extended inside the row.
Only positive divisors witnessed by a positive entry count. -/
def Witness (a : Nat → Nat) (S L t i q : Nat) : Prop :=
  ∃ j n, j ≤ i ∧ i+L ≤ j+n ∧ t+j+n ≤ S+1 ∧
    (∀ k, j ≤ k → k < j+n → q ∣ d a t k) ∧
    (∃ k, j ≤ k ∧ k < j+n ∧ d a t k ≠ 0)

/-- The weight can be any upper certificate, including the maximum of
g(g-1) over extended blocks with gcd g. -/
def Charges (a : Nat → Nat) (S L : Nat) (f : Nat → Nat → Nat) : Prop :=
  ∀ t i q, Witness a S L t i q → q * (q-1) ≤ f t i

def slice (S L : Nat) (u w : Nat → Nat) (f : Nat → Nat → Nat) (t : Nat) :=
  u t * sumRange (fun i => w i * f t i) 0 (S+2-t-L)

private theorem cat (f : Nat → Nat) (a m n : Nat) :
    sumRange f a (m+n) = sumRange f a m + sumRange f (a+m) n := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    rw [Nat.add_succ, sumRange, ih]; conv => rhs; rhs; rw [sumRange]
    rw [Nat.add_assoc a, Nat.add_assoc]

private theorem scale (f : Nat → Nat) (a n x : Nat) :
    sumRange (fun i => f i * x) a n = sumRange f a n * x := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => simp only [sumRange,ih,Nat.add_mul]

private theorem sub (f : Nat → Nat) (a n k : Nat) (h : a+n ≤ k) :
    sumRange f a n ≤ sumRange f 0 k := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [cat f 0 (a+n), cat f 0 a n, Nat.zero_add]; omega

/-- Sum all the lower bounds for initial subintervals of a sampled ramp. -/
private theorem ramp (f u : Nat → Nat) (D a n : Nat) (hu : Mesh u D)
    (h : ∀ t, a ≤ t → t < a+n → u t * (a+n-t) ≤ f t) :
    (n-D)^2 ≤ 2 * sumRange f a n := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    let g := fun t => f t - u t
    have floor : ∀ i, i < n+1 → u (a+i) ≤ f (a+i) := by
      intro i hi
      have hb := h (a+i) (by omega) (by omega)
      exact Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega)) hb
    have prev : (n-D)^2 ≤ 2 * sumRange g a n := by
      apply ih
      intro t ht he
      have hh := h t ht (by omega)
      rw [show a+(n+1)-t=a+n-t+1 by omega,Nat.mul_succ] at hh
      unfold g
      omega
    have split : sumRange g a (n+1) + sumRange u a (n+1) ≤ sumRange f a (n+1) := by
      rw [← sumRange_add]
      apply sumRange_mono
      intro j hj
      have := floor j hj
      unfold g; omega
    rw [show sumRange g a (n+1) = sumRange g a n + g (a+n) from rfl] at split
    have := hu a (n+1)
    by_cases le : D ≤ n
    · rw [show n+1-D=n-D+1 by omega, Nat.pow_two, Nat.add_mul,
        Nat.mul_add, Nat.one_mul, Nat.mul_one, ← Nat.pow_two]; omega
    · rw [show n+1-D=0 by omega]; simp

def value (a : Nat → Nat) (S r : Nat) :=
  d a r (pathColumn a S r)

private theorem piece (a : Nat → Nat) (S L b t U W : Nat) (u w : Nat → Nat)
    (f : Nat → Nat → Nat) (hl : 1 ≤ L) (hu : Mesh u U) (hw : Mesh w W)
    (hc : ∀ r i, Witness a S L r i (value a S t) → value a S t * (value a S t-1) ≤ f r i) (ht : t ≤ S) (hb : b ≤ t)
    (flat : ∀ r, b ≤ r → r ≤ t → value a S r = value a S t)
    (hv : 2 ≤ value a S t) :
    value a S t * (value a S t - 1) * ((t-b+1 - (L-1+U+W))^2) ≤
      2 * sumRange (slice S L u w f) b (t-b+1) := by
  let q := value a S t
  let j := pathColumn a S t
  let n := t-b+1-(L-1+W)
  let g := fun r => u r * (b+n-r)
  have hr := ramp g u U b n hu (fun _ _ _ => Nat.le_refl _)
  have hh : sumRange (fun r => g r * (q*(q-1))) b n ≤
      sumRange (slice S L u w f) b n := by
    apply sumRange_mono
    intro k hk
    let r := b+k
    have br : b ≤ r := by unfold r; omega
    have rt : r ≤ t := by unfold r; unfold n at hk; omega
    have hit : d (d a r) (t-r) j = q := by
      rw [← d_restart, show r+(t-r)=t by omega]; rfl
    have eq : (d a r) (leaf (d a r) (t-r) j) = d (d a r) (t-r) j := by
      rw [hit]
      unfold j
      rw [← path_restart a S r t rt ht]
      exact flat r br rt
    have base := lossless_divides (d a r) (t-r) j eq
    rw [hit] at base
    have p := leaf_bounds (d a r) (t-r) j
    have fit : j ≤ S-t := pathColumn_fit a S t
    let l := t-r+2-L
    have hi : j+l ≤ S+2-r-L := by unfold l n at *; omega
    have atCell : ∀ i, i < l → q*(q-1) ≤ f r (j+i) := by
      intro i hi'
      apply hc r (j+i)
      refine ⟨j,t-r+1,by omega,by unfold l at hi'; omega,by omega,?_,?_⟩
      · intro c h1 h2; exact base c h1 (by omega)
      · refine ⟨_,p.1,by omega,?_⟩
        rw [eq,hit]; exact Nat.ne_of_gt (show 0 < q from by unfold q; omega)
    have lower : sumRange (fun i => w i * (q*(q-1))) j l ≤
        sumRange (fun i => w i*f r i) j l := by
      apply sumRange_mono
      intro i hi'; exact Nat.mul_le_mul_left _ (atCell i hi')
    rw [scale] at lower
    have width : b+n-r ≤ l-W := by unfold l n r; unfold n at hk; omega
    have col := Nat.le_trans (Nat.mul_le_mul_right (q*(q-1))
        (Nat.le_trans width (hw j l))) (Nat.le_trans lower (sub _ _ _ _ hi))
    change u r * (b+n-r) * (q*(q-1)) ≤ u r * _
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ col
  rw [scale] at hh
  have inc : sumRange (slice S L u w f) b n ≤
      sumRange (slice S L u w f) b (t-b+1) := by
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (show n ≤ t-b+1 by unfold n; omega)
    conv => rhs; rw [hm,cat]
    omega
  rw [show t-b+1-(L-1+U+W) = n-U by unfold n; omega, Nat.mul_comm _ ((n-U)^2)]
  have hc' := Nat.mul_le_mul_right (q*(q-1)) hr
  rw [Nat.mul_assoc] at hc'
  exact Nat.le_trans hc' (Nat.mul_le_mul_left 2 (Nat.le_trans hh inc))


private theorem combine (q x y : Nat) (hq : 1 ≤ q) :
    (q-1)*(x+y)^2 ≤ q*(q-1)*x^2 + q*y^2 := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hq
  rw [hd,show 1+d-1=d by omega]
  have h : 2*(d*x)*y ≤ (d*x)^2+y^2 := by
    generalize d*x = z
    rcases Nat.le_total z y with h|h
    · obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le h; rw [hw]; grind
    · obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le h; rw [hw]; grind
  have : d*(x+y)^2 + ((d*x)^2+y^2) =
      ((1+d)*d*x^2 + (1+d)*y^2) + 2*(d*x)*y := by grind
  omega

theorem chain (a : Nat → Nat) (S A L U W Q : Nat) (u w : Nat → Nat)
    (f : Nat → Nat → Nat) (hl : 1 ≤ L) (hu : Mesh u U) (hw : Mesh w W)
    (hc : ∀ r i q, Q ≤ q → q ≤ value a S A → Witness a S L r i q → q * (q-1) ≤ f r i)
    (t : Nat) (floorQ : Q ≤ value a S t) (ha : A ≤ t) (ht : t ≤ S) (hv : 2 ≤ value a S t) :
    (value a S t-1) *
      (t-A+1-(L-1+U+W)*(value a S A-value a S t+1))^2 ≤
    2 * sumRange (slice S L u w f) A (t-A+1) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    let q := value a S t
    let D := L-1+U+W
    let F := slice S L u w f
    obtain ⟨b,⟨hb,eq⟩,first⟩ := least_nat_witness
      (P := fun b => A ≤ b ∧ value a S b = q) ⟨t,ha,rfl⟩
    have bt := first t ⟨ha,rfl⟩
    have mono (i j : Nat) (h : i ≤ j) (hj : j ≤ S) : value a S j ≤ value a S i := by
      unfold value
      rw [path_restart a S i j h hj]
      have z := (leaf_bounds (d a i) (j-i) (pathColumn a S j)).2.2
      rw [← d_restart,show i+(j-i)=j by omega] at z; exact z
    have flat (r : Nat) (lo : b ≤ r) (hi : r ≤ t) : value a S r = value a S t :=
      Nat.le_antisymm (Nat.le_trans (mono b r lo (by omega)) (Nat.le_of_eq eq)) (mono r t hi ht)
    have pay := piece a S L b t U W u w f hl hu hw (fun r i => hc r i _ floorQ (mono A t ha ht)) ht bt flat hv
    change q*(q-1)*(t-b+1-D)^2 ≤ 2*sumRange F b (t-b+1) at pay
    change (q-1)*(t-A+1-D*(value a S A-q+1))^2 ≤ 2*sumRange F A (t-A+1)
    have hq : 2 ≤ q := hv
    by_cases eb : b = A
    · subst b
      rw [eq,Nat.sub_self, Nat.zero_add, Nat.mul_one]
      rw [Nat.mul_assoc] at pay
      exact Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega)) pay
    obtain ⟨p,hp⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
    have ap : A ≤ p := by omega
    have pt : p < t := by omega
    have big : q < value a S p := by
      have le : q ≤ value a S p := mono p t (by omega) ht
      exact Nat.lt_of_not_ge fun h => by
        have := first p ⟨ap,Nat.le_antisymm h le⟩; omega
    let x := t-b+1-D
    let y := p-A+1-D*(value a S A-value a S p+1)
    have back : q*y^2 ≤ 2*sumRange F A (p-A+1) :=
      Nat.le_trans (Nat.mul_le_mul_right _ (by omega : q ≤ value a S p-1))
        (ih p pt (by omega) ap (by omega) (by omega))
    have gap : t-A+1-D*(value a S A-q+1) ≤ x+y := by
      have := mono A p ap (by omega)
      have hh := Nat.mul_le_mul_left D
        (show value a S A-value a S p+1+1 ≤ value a S A-q+1 by omega)
      rw [Nat.mul_succ] at hh
      unfold x y; omega
    have all := Nat.le_trans (Nat.mul_le_mul_left (q-1) (Nat.pow_le_pow_left gap 2))
      (Nat.le_trans (combine q x y (by omega)) (Nat.add_le_add pay back))
    conv => rhs; rw [show t-A+1=(p-A+1)+(t-b+1) by omega, cat F,show A+(p-A+1)=b by omega,
      Nat.mul_add,Nat.add_comm (2 * sumRange F A _)]
    exact all

/-- Global obstruction on a mesh of row and column samples. The mesh
may omit rows or columns. A is an arbitrary initial cut. -/
theorem triangular_content (a : Nat → Nat) (S A L U W : Nat) (u w : Nat → Nat)
    (f : Nat → Nat → Nat) (hl : 1 ≤ L) (hu : Mesh u U) (hw : Mesh w W)
    (hc : Charges a S L f) (ha : A ≤ S) :
    (d a S 0-1) *
      (S-A+1-(L-1+U+W)*(d a A (pathColumn a S A)-d a S 0+1))^2 ≤
    2 * sumRange (slice S L u w f) A (S-A+1) := by
  by_cases hv : 2 ≤ d a S 0
  · have top : value a S S = d a S 0 := by
      have h := pathColumn_fit a S S
      unfold value
      rw [show pathColumn a S S=0 by omega]
    have h := chain a S A L U W 0 u w f hl hu hw (fun r i q _ _ => hc r i q) S (Nat.zero_le _) ha (Nat.le_refl _) (by rwa [top])
    rw [top] at h
    exact h
  · rw [show d a S 0-1=0 by omega,Nat.zero_mul]; exact Nat.zero_le _


private def mx (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n+1 => max (mx f n) (f (n+1))

private theorem le_mx (f : Nat → Nat) (i n : Nat) (hi : i ≤ n) : f i ≤ mx f n := by
  induction n with
  | zero => rw [show i=0 by omega,mx]; exact Nat.le_refl _
  | succ n ih =>
    rw [mx]
    by_cases e : i = n+1
    · subst i; exact Nat.le_max_right _ _
    exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

private def score (a : Nat → Nat) (S L t i j n : Nat) :=
  if j ≤ i ∧ i+L ≤ j+n+1 ∧ t+j+n ≤ S then
    let g := RootContent.intervalGcd (d a t) j n
    g*(g-1)
  else 0

def content (a : Nat → Nat) (S L t i : Nat) :=
  mx (fun j => mx (score a S L t i j) S) S

theorem content_charges (a : Nat → Nat) (S L : Nat) :
    Charges a S L (content a S L) := by
  rintro t i q ⟨j, n, ji, eq, fit, div, k, lo, hi, nz⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  apply Nat.le_trans _ (le_mx _ j S (by omega))
  apply Nat.le_trans _ (le_mx _ m S (by omega))
  unfold score
  rw [ite_eq_left (by omega)]
  let g := RootContent.intervalGcd (d a t) j m
  have qg : q ∣ g := (RootContent.dvd_intervalGcd_iff _ _ _ _).mpr fun l hl =>
    div (j+l) (by omega) (by omega)
  have gk : g ∣ d a t k := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le lo
    exact (RootContent.dvd_intervalGcd_iff (d a t) g j m).mp (Nat.dvd_refl g) l (by omega)
  have le := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos gk (by omega)) qg
  exact Nat.mul_le_mul le (Nat.sub_le_sub_right le _)

def lattice (P i : Nat) := ((i+1)/P-i/P)*P

theorem lattice_mesh (P : Nat) (hp : 0 < P) : Mesh (lattice P) (P-1) := by
  intro a n
  have eq : sumRange (lattice P) a n + (a/P)*P = ((a+n)/P)*P := by
    induction n with
    | zero => simp [sumRange]
    | succ n ih =>
      rw [sumRange,Nat.add_right_comm, ih,lattice,← Nat.add_mul, Nat.add_sub_of_le
        (Nat.div_le_div_right (Nat.le_succ (a+n)))]
      rfl
  have u := Nat.mod_add_div (a+n) P
  have v := Nat.mod_add_div a P
  rw [Nat.mul_comm P] at u v
  have := Nat.mod_lt (a+n) hp
  omega

/-- Only sampled horizontal data and a cap on the initial cut are tested. -/
def Budget (a : Nat → Nat) (S C : Nat) : Prop :=
  ∃ A L U W H u w, A ≤ S ∧ 1 ≤ L ∧ Mesh u U ∧ Mesh w W ∧
    (∀ i, A+i ≤ S → d a A i ≤ H) ∧
    2*sumRange (slice S L u w (content a S L)) A (S-A+1) <
    C*(S-A+1-(L-1+U+W)*H)^2

theorem tip_bound (a : Nat → Nat) (S C : Nat) (ok : Budget a S C) :
    d a S 0 ≤ C := by
  obtain ⟨A,L,U,W,H,u,w,ha,hl,hu,hw,hh,b⟩ := ok
  have t := triangular_content a S A L U W u w _ hl hu hw (content_charges a S L) ha
  apply Nat.le_of_not_gt
  intro contra
  have h := hh (pathColumn a S A) (by have := pathColumn_fit a S A; omega)
  have fit := (leaf_bounds (d a A) (S-A) 0).2.2
  rw [← d_restart, show A+(S-A)=S by omega] at fit
  change d a S 0 ≤ d a A (pathColumn a S A) at fit
  have e := Nat.mul_le_mul_left (L-1+U+W)
    (show d a A (pathColumn a S A) - d a S 0 + 1 ≤ H by omega)
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul (by omega : C ≤ d a S 0-1)
    (Nat.pow_le_pow_left (Nat.sub_le_sub_left e _) 2)) t) b

theorem prime_consequences (C T : Nat) (hc : 1 ≤ C)
    (hbudget : ∀ s, T ≤ s → Budget h1 s C) :
    ((∀ N, T ≤ N → ∃ t, N ≤ t ∧ h t 0 % 2 = 1) →
      ∃ K, ∀ k, K ≤ k → d nthPrime k 0 ≤ 2*C-1) ∧
    (C ≤ 3 → PhaseRecurrence.ClassExits →
      ∀ N, ∃ t, max T N ≤ t ∧ RootContent.fullRoot t = 1) := by
  have cap : ∀ s, T ≤ s → h s 0 ≤ C := fun s hs => tip_bound h1 s C (hbudget s hs)
  exact ⟨SingleAncestor.eventual_fullRoot_cap_of_half_cap_and_odd_visits C T hc cap,
    fun h3 exits => RootContent.prime_units_of_half_cap_three exits T
      (fun s hs => Nat.le_trans (cap s hs) h3)⟩

end Conjecture.MeshContent

