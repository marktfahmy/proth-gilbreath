import Conjecture.MeshContent
import Conjecture.BoundaryDensity

namespace Conjecture.AnnularContent

open RootLyapunov GreedyFootprint RecordLoss MeshContent

/-- Plane of sampled scores, with a common upper bound for the first row.
The block itself suffices for a test, as every extension contains it. -/
structure Gauge (a : Nat → Nat) (N H R Q : Nat) where
  L : Nat
  U : Nat
  W : Nat
  u : Nat → Nat
  w : Nat → Nat
  f : Nat → Nat → Nat
  hl : 1 ≤ L
  hu : Mesh u U
  hw : Mesh w W
  room : 2*((L-1+U+W)*H) ≤ R
  pay : ∀ s, s ≤ N → ∀ t i q, Q ≤ q → q ≤ H → Witness a s L t i q → q ≤ f t i

def mass {a N H R Q} (g : Gauge a N H R Q) (t : Nat) :=
  g.u t * sumRange (fun i => g.w i * g.f t i) 0 (2*R+1)

def V (a : Nat → Nat) (S j : Nat) := value a S (S-j)

private theorem mono (a : Nat → Nat) (S j k : Nat) (h : j ≤ k) :
    V a S j ≤ V a S k := by
  unfold V value
  rw [path_restart a S (S-k) (S-j) (by omega) (by omega)]
  have z := (leaf_bounds (d a (S-k)) (S-j-(S-k)) (pathColumn a S (S-j))).2.2
  rw [← d_restart, show S-k+(S-j-(S-k))=S-j by omega] at z
  exact z

private theorem top (a : Nat → Nat) (S : Nat) : V a S 0 = d a S 0 := by
  unfold V value
  rw [Nat.sub_zero,show pathColumn a S S=0 by have := pathColumn_fit a S S; omega]

private theorem capV (a : Nat → Nat) (S N H k : Nat) (sn : S ≤ N)
    (cap : ∀ i, i ≤ N → a i ≤ H) : V a S k ≤ H :=
  cone_cap a _ _ H fun _ _ le => cap _ (by have := pathColumn_fit a S (S-k); omega)

private theorem scale (g : Nat → Nat) (A n c : Nat) :
    sumRange (fun t => c * g t) A n = c * sumRange g A n := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => simp only [sumRange,ih,Nat.mul_add]

private theorem sub (f : Nat → Nat) (A n m : Nat) (nm : n ≤ m) :
    sumRange f A n ≤ sumRange f A m := by
  induction m with
  | zero => rw [show n=0 by omega]; exact Nat.le_refl _
  | succ m ih =>
    by_cases h : n=m+1
    · rw [h]; exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

/-- A slowly growing annulus pays a quadratic area in the first moment. -/
theorem annulus {a N H R Q} (g : Gauge a N H R Q) (S K : Nat) (fit : 2*R ≤ S)
    (sn : S ≤ N) (cap : ∀ i, i ≤ N → a i ≤ H) (floorQ : 2 ≤ Q) (big : Q ≤ V a S R)
    (ratio : V a S (2*R) ≤ K * V a S R) :
    R^2 ≤ 16*K * sumRange (mass g) (S-2*R) (R+1) := by
  let A := S-2*R
  let t := S-R
  let G := value a S A
  let q := value a S t
  let D := g.L-1+g.U+g.W
  let F := fun r i => G * g.f r i
  have hq : Q ≤ q := big
  have hc : G ≤ H := capV a S N H (2*R) sn cap
  have h := chain a S A g.L g.U g.W Q g.u g.w F g.hl g.hu g.hw
    (fun r i v lo hi hit => Nat.le_trans
      (Nat.mul_le_mul_left v (Nat.sub_le _ 1)) (Nat.mul_le_mul hi
        (g.pay S sn r i v lo (Nat.le_trans hi hc) hit))) t hq
    (by unfold A t; omega) (by unfold t; omega) (Nat.le_trans floorQ hq)
  rw [show t-A+1=R+1 by unfold A t; omega] at h
  let Z := R+1-D*(G-q+1)
  let E := sumRange (mass g) A (R+1)
  have le : sumRange (slice S g.L g.u g.w F) A (R+1) ≤ G * E := by
    unfold E
    rw [← scale]
    apply sumRange_mono
    intro j hj
    unfold slice mass F
    conv => lhs; rhs; arg 1; ext i; rw [Nat.mul_left_comm]
    rw [scale,Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (sub _ _ _ _ (by
      have := g.hl; unfold A; omega)))
  have paid : (q-1)*Z^2 ≤ 2*(G*E) := Nat.le_trans h (Nat.mul_le_mul_left 2 le)
  have rbound : R ≤ 2*Z := by
    have room : 2*(D*H) ≤ R := g.room
    have : q ≤ G := mono a S R (2*R) (by omega)
    have := Nat.mul_le_mul_left D (by omega : G-q+1 ≤ H)
    unfold Z; omega
  have gbound : G ≤ K * (2*(q-1)) :=
    Nat.le_trans ratio (Nat.mul_le_mul_left K (show q ≤ 2*(q-1) by omega))
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < q-1)
  calc
    (q-1)*R^2 ≤ (q-1)*(2*Z)^2  := by exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left rbound 2)
    _ = 4*((q-1)*Z^2) := by grind
    _ ≤ 4*(2*(K*(2*(q-1))*E))  := by exact Nat.mul_le_mul_left _ (Nat.le_trans paid
        (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ gbound)))
    _ = (q-1)*(16*K*E) := by grind


def slow (a : Nat → Nat) (K R s : Nat) :=
  if 3 ≤ d a s 0 ∧ V a s (2*R) ≤ K * V a s R then 1 else 0

private theorem swap (f : Nat → Nat → Nat) (n m : Nat) :
    sumRange (fun j => sumRange (f j) 0 m) 0 n =
    sumRange (fun i => sumRange (fun j => f j i) 0 n) 0 m := by
  induction n with
  | zero =>
    have h : sumRange (fun _ => 0) 0 m = 0 := by
      induction m <;> simp_all [sumRange]
    simp [sumRange,h]
  | succ n ih =>
    rw [sumRange,ih]
    conv => rhs; arg 1; ext i; rw [sumRange]
    rw [sumRange_add]

private theorem shift (f : Nat → Nat) (A m : Nat) :
    sumRange (fun j => f (A+j)) 0 m = sumRange f A m := by
  induction m <;> simp_all [sumRange]

private theorem constant (n x : Nat) : sumRange (fun _ => x) 0 n = n*x := by
  induction n <;> simp_all [sumRange,Nat.succ_mul]

private theorem cat (f : Nat → Nat) (m n : Nat) :
    sumRange f 0 (m+n) = sumRange f 0 m + sumRange f m n := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    rw [Nat.add_succ,sumRange,ih]
    conv => rhs; rhs; rw [sumRange]
    simp [Nat.add_assoc]

private theorem windows (f : Nat → Nat) (A B R : Nat) (fit : 2*R ≤ A) :
    sumRange (fun j => sumRange f (A+j-2*R) (R+1)) 0 B ≤
    (R+1)*sumRange f 0 (A+B) := by
  let F := fun j i => f (A+j-2*R+i)
  have h : sumRange (fun j => sumRange f (A+j-2*R) (R+1)) 0 B =
      sumRange (fun j => sumRange (F j) 0 (R+1)) 0 B := by simp [F,shift]
  rw [h,swap,← constant]
  apply sumRange_mono
  intro j hj
  have eq : (fun i => F i (0+j)) = fun i => f (A+j-2*R+i) := by
    funext i; unfold F; congr 1; omega
  rw [eq,shift]
  have h := sub f 0 ((A+j-2*R)+B) (A+B) (by omega)
  rw [cat] at h
  omega

/-- One spatial census pays simultaneously for every eligible tip time. -/
theorem covering {a A B H R} (g : Gauge a (A+B) H R 3) (K D : Nat)
    (fit : 2*R ≤ A) (rp : 0 < R) (cap : ∀ i, i ≤ A+B → a i ≤ H)
    (budget : 32*K*D * sumRange (mass g) 0 (A+B) ≤ R*B) :
    D * sumRange (fun j => slow a K R (A+j)) 0 B ≤ B := by
  have h : R^2 * sumRange (fun j => slow a K R (A+j)) 0 B ≤
      16*K * sumRange (fun j => sumRange (mass g) (A+j-2*R) (R+1)) 0 B := by
    rw [← scale,← scale]
    apply sumRange_mono
    intro j hj
    simp only [Nat.zero_add,slow]
    split
    · rename_i yes
      rw [Nat.mul_one]
      exact annulus g _ K (by omega) (by omega) cap (by decide) (Nat.le_trans yes.1 (by rw [← top]; exact mono a _ 0 R (by omega))) yes.2
    · simp
  have h' := Nat.le_trans h (Nat.mul_le_mul_left (16*K)
    (Nat.le_trans (windows (mass g) A B R fit)
      (Nat.mul_le_mul_right _ (by omega : R+1 ≤ 2*R))))
  let W := sumRange (fun j => slow a K R (A+j)) 0 B
  let E := sumRange (mass g) 0 (A+B)
  apply Nat.le_of_mul_le_mul_left _ (by exact Nat.pow_pos rp (n:=2))
  calc
    R^2*(D*W) = D*(R^2*W) := by grind
    _ ≤ D*(16*K*(2*R*E)) := Nat.mul_le_mul_left D h'
    _ = R*(32*K*D*E) := by grind
    _ ≤ R*(R*B) := Nat.mul_le_mul_left R budget
    _ = R^2*B := by grind


def many (a : Nat → Nat) (s : Nat) := if 3 ≤ d a s 0 then 1 else 0

private theorem ratios (a : Nat → Nat) (S K : Nat) (R : Nat → Nat)
    (sep : ∀ j, 2*R j ≤ R (j+1)) (big : 3 ≤ d a S 0) :
    ∀ m, K^(m - sumRange (fun j => slow a K (R j) S) 0 m) ≤ V a S (R m) := by
  intro m
  induction m with
  | zero =>
    have := mono a S 0 (R 0) (Nat.zero_le _)
    rw [top] at this
    simp only [sumRange,Nat.sub_zero,Nat.pow_zero]
    omega
  | succ m ih =>
    rw [sumRange,Nat.zero_add]
    apply Nat.le_trans _ (mono a S _ _ (sep m))
    by_cases good : V a S (2*R m) ≤ K * V a S (R m)
    · rw [slow,ite_eq_left ⟨big,good⟩,Nat.succ_sub_succ_eq_sub]
      exact Nat.le_trans ih (mono a S _ _ (by omega))
    rw [slow,ite_eq_right (by simp [good]),Nat.add_zero]
    simp only [Nat.add_zero]
    let b := sumRange (fun j => slow a K (R j) S) 0 m
    by_cases le : b ≤ m
    · rw [Nat.succ_sub le,Nat.pow_succ,Nat.mul_comm]
      exact Nat.le_trans (Nat.mul_le_mul_left K ih) (Nat.le_of_not_ge good)
    · rw [Nat.sub_eq_zero_of_le (show m+1 ≤ b by omega),Nat.pow_zero]
      have := mono a S 0 (2*R m) (Nat.zero_le _)
      rw [top] at this
      omega

/-- The number of heights tested is twice m. The radii need not fill an
interval of scales. The tests can use different meshes and block sizes. -/
theorem census (a : Nat → Nat) (A B H K D m : Nat) (R : Nat → Nat)
    (mp : 0 < m) (kp : 1 ≤ K) (height : H < K^m)
    (cap : ∀ i, i ≤ A+B → a i ≤ H) (sep : ∀ j, 2*R j ≤ R (j+1))
    (tests : ∀ j, j < 2*m → 2*R j ≤ A ∧ 0 < R j ∧
      ∃ g : Gauge a (A+B) H (R j) 3, 32*K*D * sumRange (mass g) 0 (A+B) ≤ R j*B) :
    D * sumRange (many a) A B ≤ 2*B := by
  let F := fun j i => slow a K (R j) (A+i)
  have each : m * sumRange (many a) A B ≤
      sumRange (fun i => sumRange (fun j => F j i) 0 (2*m)) 0 B := by
    rw [← shift,← scale]
    apply sumRange_mono
    intro i hi
    simp only [Nat.zero_add,many]
    split
    · rename_i big
      rw [Nat.mul_one]
      apply Nat.le_of_not_gt
      intro few
      have p := ratios a (A+i) K R sep big (2*m)
      have h := Nat.le_trans p (capV a (A+i) (A+B) H _ (by omega) cap)
      have hm : m ≤ 2*m - sumRange (fun j => F j i) 0 (2*m) := by omega
      exact Nat.not_le_of_lt height (Nat.le_trans (Nat.pow_le_pow_right kp hm) h)
    · simp
  rw [← swap F] at each
  have bound : D * sumRange (fun j => sumRange (F j) 0 B) 0 (2*m) ≤ (2*m)*B := by
    rw [← scale,← constant (2*m) B]
    apply sumRange_mono
    intro j hj
    obtain ⟨fit,rp,g,budget⟩ := tests (0+j) (by omega)
    exact covering g K D fit rp cap budget
  have h := Nat.le_trans (Nat.mul_le_mul_left D each) bound
  rw [Nat.mul_left_comm, Nat.mul_comm 2,Nat.mul_assoc m] at h
  exact Nat.le_of_mul_le_mul_left h mp

end Conjecture.AnnularContent


namespace Conjecture.AnnularContent

open RootLyapunov BoundaryDensity

def gaps := d nthPrime 1

/-- The arithmetic estimate concerns moving spatial averages at a choice
of separated scales. K can be any fixed integer. -/
def CensusEstimate (K : Nat) : Prop :=
  ∀ D : Nat, ∃ n0, ∀ n, n0 ≤ n →
    ∃ A B H m, ∃ R : Nat → Nat, A+B=n ∧ D*A ≤ n ∧ 0 < m ∧ H < K^m ∧
      (∀ i, i ≤ n → gaps i ≤ H) ∧ (∀ j, 2*R j ≤ R (j+1)) ∧
      (∀ j, j < 2*m → 2*R j ≤ A ∧ 0 < R j ∧
        ∃ g : Gauge gaps n H (R j) 3, 32*K*D * sumRange (mass g) 0 n ≤ R j*B)

theorem prime_density (K : Nat) (kp : 1 ≤ K) (estimate : CensusEstimate K) :
    ZeroMean failure := by
  intro D
  obtain ⟨n0,ok⟩ := estimate (3*D)
  refine ⟨n0,?_⟩
  intro n hn
  obtain ⟨A,B,H,m,R,rfl,short,mp,h,cap,sep,tests⟩ := ok n hn
  have count := census gaps A B H K (3*D) m R mp kp h cap sep tests
  have eq : failure = many gaps := by
    funext s
    have odd := prime_left_odd (k:=s+1) (by omega)
    unfold BoundaryDensity.failure many gaps
    rw [← d_restart,Nat.add_comm 1]
    split <;> split <;> omega
  have pre : sumRange failure 0 A ≤ A := by
    apply Nat.le_trans _ (Nat.le_of_eq (show A*1=A by omega))
    rw [← constant A 1]
    apply sumRange_mono
    intro j hj
    unfold BoundaryDensity.failure; split <;> omega
  rw [cat,Nat.mul_add]
  rw [← eq] at count
  have p := Nat.mul_le_mul_left D pre
  rw [Nat.mul_assoc] at short count
  omega

end Conjecture.AnnularContent
