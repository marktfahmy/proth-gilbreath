import Conjecture.PrimeSpacingMass
import Conjecture.EastCensus
import Conjecture.AdaptivePersistence

namespace Conjecture.SparseOrigins
open RootLyapunov GreedyFootprint EastCompression

/-- On a straight path with no loss, the base has a single possible
nonzero entry. Either orientation is allowed. -/
theorem cleared (a : Nat → Nat) (B i : Nat)
    (edge : leaf a B i = i ∨ leaf a B i = i+B)
    (equal : d a B i = a (leaf a B i)) :
    ∀ j, i ≤ j → j ≤ i+B → j ≠ leaf a B i → a j = 0 := by
  induction B generalizing a with
  | zero => simp [leaf]; intros; omega
  | succ B ih =>
    let k := leaf (d a 1) B i
    have mid : i ≤ k ∧ k ≤ i+B := ⟨(leaf_bounds _ _ _).1, (leaf_bounds _ _ _).2.1⟩
    have step : leaf a (B+1) i = leaf a 1 k := by
      rw [Nat.add_comm B 1,leaf_restart]
    have tip := leaf_bounds a 1 k
    rw [step,Nat.add_comm B 1,d_restart] at equal
    have d1 := (leaf_bounds (d a 1) B i).2.2
    change d (d a 1) B i ≤ d a 1 k at d1
    have cost : d a 1 k = a (leaf a 1 k) := by omega
    rw [step] at edge ⊢
    have sides : k = i ∨ k = i+B := by omega
    have prev := ih (d a 1) sides (equal.trans cost.symm)
    have link (x : Nat) (l : i ≤ x) (u : x ≤ i+B) (ne : x ≠ k) : a x = a (x+1) := by
      have z := prev x l u ne
      simp only [d,absDiff] at z
      omega
    have near : (leaf a 1 k=k ∧ a (k+1)=0) ∨ (leaf a 1 k=k+1 ∧ a k=0) := by
      rw [leaf] at cost ⊢
      by_cases h : d a 0 (k+1) ≤ d a 0 k
      · rw [ite_eq_left h] at cost ⊢; simp only [leaf,d,absDiff] at cost h ⊢; exact .inl ⟨trivial,by omega⟩
      · rw [ite_eq_right h] at cost ⊢; simp only [leaf,d,absDiff] at cost h ⊢; exact .inr ⟨trivial,by omega⟩
    intro j lo hi ne
    rcases near with ⟨eq,z⟩|⟨eq,z⟩
    · have : k=i := by omega
      have go (n : Nat) (hn : n ≤ B) : a (k+1+n)=0 := by
        induction n with
        | zero => exact z
        | succ n ih' =>
          rw [← Nat.add_assoc, ← link _ (by omega) (by omega) (by omega)]
          exact ih' (by omega)
      exact (show a j = a (k+1+(j-(k+1))) by rw [Nat.add_sub_of_le (by omega)]).trans
        (go _ (by omega))
    · have : k=i+B := by omega
      have go (n : Nat) (hn : n ≤ B) : a (k-n)=0 := by
        induction n with
        | zero => exact z
        | succ n ih' =>
          rw [link _ (by omega) (by omega) (by omega), show k-(n+1)+1=k-n by omega]
          exact ih' (by omega)
      rw [← Nat.sub_sub_self (by omega : j ≤ k)]
      exact go _ (by omega)

/-- Count the slabs on which the path uses both directions. -/
def mixed (p : Nat → Nat) (B k : Nat) :=
  if p k = p (k+1) ∨ p k = p (k+1) + B then 0 else 1

def Chain (a p : Nat → Nat) (B M j : Nat) : Prop :=
  p 0 = j ∧ 0 < d a (M*B) (p M) ∧
  ∀ k, k < M → p k = leaf (d a (k*B)) B (p (k+1))

private theorem links {a p : Nat → Nat} {B M j : Nat}
    (h : Chain a p B M j) (k : Nat) (hk : k ≤ M) :
    leaf a (k*B) (p k) = j ∧ p k ≤ j ∧ 0 < d a (k*B) (p k) := by
  have id (t : Nat) (b : t ≤ M) : leaf a (t*B) (p t) = j := by
    induction t with
    | zero => simpa [leaf] using h.1
    | succ t ih =>
      rw [Nat.succ_mul,leaf_restart, ← h.2.2 t b]
      exact ih (by omega)
  refine ⟨id k hk, (id k hk) ▸ (leaf_bounds a _ (p k)).1,?_⟩
  have top (m : Nat) (b : k ≤ m) (e : m ≤ M) :
      d a (m*B) (p m) ≤ d a (k*B) (p k) := by
    induction m with
    | zero => rw [show k=0 by omega]; exact Nat.le_refl _
    | succ m ih =>
      by_cases eq : k=m+1
      · rw [eq]; exact Nat.le_refl _
      apply Nat.le_trans _ (ih (by omega) (by omega))
      rw [Nat.succ_mul,d_restart]
      have lo := (leaf_bounds (d a (m*B)) B (p (m+1))).2.2
      rwa [← h.2.2 m e] at lo
  exact Nat.lt_of_lt_of_le h.2.1 (top M hk (by omega))

private def height (a p : Nat → Nat) (B k : Nat) := d a (k*B) (p k)

private def free (a w : Nat → Nat) (p : Nat → Nat → Nat) (B k j : Nat) :=
  if 0 < w j ∧ mixed (p j) B k = 0 ∧
    height a (p j) B k = height a (p j) B (k+1) then 1 else 0

private theorem pack {a w : Nat → Nat} {p : Nat → Nat → Nat} {B M N : Nat}
    (hb : 0 < B) (ok : ∀ j, j < N → 0 < w j → Chain a (p j) B M j)
    (k : Nat) (hk : k < M) :
    total (free a w p B k) N ≤ 2*(N/B+1) := by
  let bin := fun j => 2*(p j k/B) + if p j k=p j (k+1) then 0 else 1
  let rel := fun j y => bin j = y
  rw [← one (2*(N/B+1))]
  apply Persistence.cover _ _ _ _ _ _ rel
  · intro x _ _
    unfold free
    split <;> omega
  · intro x _ u f
    have hit : 0 < w x := by
      unfold free at f
      split at f
      · next h => exact h.1
      omega
    have bound := (links (ok x (by omega) hit) k (by omega)).2.1
    have step : p x k / B ≤ N/B := Nat.div_le_div_right (by omega)
    refine ⟨bin x,by omega,?_,rfl⟩
    unfold bin
    split <;> omega
  · intro y _ _ x z _ le u fx fz hx hz
    have good (j : Nat) (f : 0 < free a w p B k j) :
        0 < w j ∧ (p j k=p j (k+1) ∨ p j k=p j (k+1)+B) ∧
        d a (k*B) (p j k) = d a ((k+1)*B) (p j (k+1)) := by
      unfold free at f
      split at f
      · next e =>
          refine ⟨e.1,?_,e.2.2⟩
          have m := e.2.1
          unfold mixed at m
          split at m <;> first | assumption | omega
      omega
    have avoid (j l : Nat) (fj : 0 < free a w p B k j) (fl : 0 < free a w p B k l)
        (bj : j < N) (bl : l < N)
        (a1 : p j (k+1) ≤ p l k) (a2 : p l k ≤ p j (k+1)+B) : j=l := by
      have cj := ok _ bj (good _ fj).1
      have cl := ok _ bl (good _ fl).1
      have idj := links cj k (by omega)
      have idl := links cl k (by omega)
      have e := cj.2.2 k hk
      have z1 := (good _ fj).2.1
      have z2 := (good _ fj).2.2
      rw [e] at z1
      rw [e,Nat.succ_mul,d_restart] at z2
      by_cases eq : p l k=p j k
      · rw [← idj.1, ← idl.1,eq]
      have zero := cleared _ _ _ z1 z2.symm (p l k) a1 a2 (by rw [← e]; exact eq)
      exact False.elim ((Nat.ne_of_gt idl.2.2) zero)
    have near (j : Nat) : p j k/B * B ≤ p j k ∧ p j k < p j k/B * B+B := by
      have lob := Nat.div_mul_le_self (p j k) B
      have upb := Nat.mod_lt (p j k) hb
      have eq := Nat.div_add_mod (p j k) B
      rw [Nat.mul_comm B] at eq
      omega
    have bx : x<N := by omega
    have bz : z<N := by omega
    have xn := near x
    have zn := near z
    have sx := (good _ fx).2.1
    have sz := (good _ fz).2.1
    unfold rel bin at hx hz
    have same : p x k / B = p z k / B := by split at hx <;> split at hz <;> omega
    rw [same] at xn
    by_cases fit : p x (k+1) ≤ p z k ∧ p z k ≤ p x (k+1)+B
    · have := avoid x z fx fz bx bz fit.1 fit.2
      omega
    have back : p z (k+1) ≤ p x k ∧ p x k ≤ p z (k+1)+B := by
      split at hx <;> split at hz <;> omega
    have := avoid z x fz fx bz bx back.1 back.2
    omega


/-- Count source labels, choosing any one positive path per label. -/
theorem sparse {a w : Nat → Nat} {p : Nat → Nat → Nat} {B M N K : Nat}
    (hb : 0 < B) (unit : ∀ j, j < N → w j ≤ 1)
    (ok : ∀ j, j < N → 0 < w j → Chain a (p j) B M j ∧ total (mixed (p j) B) M ≤ K) :
    M * total w N ≤ K * total w N + total a N + M*(2*(N/B+1)) := by
  let f := free a w p B
  have single (j : Nat) (bj : j < N) :
      M * w j ≤ K * w j + a j + total (fun k => f k j) M := by
    by_cases hit : 0 < w j
    · obtain ⟨ch,cap⟩ := ok j bj hit
      let V := height a (p j) B
      have costs (n : Nat) (hn : n ≤ M) :
          n + V n ≤ total (mixed (p j) B) n + V 0 + total (fun k => f k j) n := by
        induction n with
        | zero => simp [total,sumRange]
        | succ n ih =>
          have prev := ih (by omega)
          have lower : V (n+1) ≤ V n := by
            unfold V height
            rw [Nat.succ_mul,d_restart]
            have b := (leaf_bounds (d a (n*B)) B (p j (n+1))).2.2
            rwa [← ch.2.2 n hn] at b
          have paid : 1 + V (n+1) ≤ V n + mixed (p j) B n + f n j := by
            by_cases full : V n = V (n+1) ∧ mixed (p j) B n = 0
            · have ef : f n j = 1 := ite_eq_left ⟨hit,full.2,full.1⟩
              omega
            omega
          unfold total at *
          rw [sumRange,sumRange,Nat.zero_add]
          omega
      have paid := costs M (by omega)
      have init : V 0 = a j := by simp [V,height,ch.1,d]
      have := unit j bj
      rw [show w j = 1 by omega,Nat.mul_one,Nat.mul_one]
      omega
    rw [show w j=0 by omega,Nat.mul_zero]
    omega
  have all := mono _ _ N single
  have trans := swap f M N
  have bound := mono (fun k => total (f k) N) (fun _ => 2*(N/B+1)) M
    (fun k hk => pack hb (fun j h wj => (ok j h wj).1) k hk)
  have rep (x n : Nat) : total (fun _ => x) n = n*x := by
    induction n with
    | zero => simp [total,sumRange]
    | succ n ih =>
      rw [Nat.succ_mul,← ih]
      rfl
  rw [rep] at bound
  rw [scale,show total (fun j => K*w j + a j + total (fun k => f k j) M) N =
    total (fun j => K*w j) N + total a N + total (fun j => total (fun k => f k j) M) N by
      unfold total; rw [sumRange_add,sumRange_add], scale, ← trans] at all
  exact Nat.le_trans all (Nat.add_le_add_left bound _)


def column (a : Nat → Nat) (s i t : Nat) := leaf (d a t) (s-t) i

theorem restart (a : Nat → Nat) (s i t l : Nat) (h : t+l ≤ s) :
    column a s i t = leaf (d a t) l (column a s i (t+l)) := by
  unfold column
  rw [show s-t=l+(s-(t+l)) by omega,leaf_restart]
  congr 2
  exact funext fun j => (d_restart a t l j).symm

def left (p : Nat → Nat) (t : Nat) := p t - p (t+1)

/-- j=0 carries no turn. Subsequent indices compare consecutive moves. -/
def turn (p : Nat → Nat) (j : Nat) :=
  if j=0 ∨ left p (j-1) = left p j then 0 else 1

private theorem turns {p : Nat → Nat} {s : Nat}
    (moves : ∀ t, t < s → p (t+1) ≤ p t ∧ p t ≤ p (t+1)+1)
    (B M : Nat) (fit : M*B ≤ s) :
    total (mixed (fun k => p (k*B)) B) M ≤ total (turn p) (M*B) := by
  have up (i j : Nat) (h : i ≤ j) : total (turn p) i ≤ total (turn p) j := by
    induction j with
    | zero => rw [show i=0 by omega]; exact Nat.le_refl _
    | succ j ih =>
      by_cases e : i=j+1
      · rw [e]; exact Nat.le_refl _
      exact Nat.le_trans (ih (by omega)) (Nat.le_add_right ..)
  induction M with
  | zero => simp [total,sumRange]
  | succ M ih =>
    rw [Nat.succ_mul] at fit ⊢
    let t := M*B
    have prev := ih (by omega)
    have next := up (M*B) (M*B+B) (by omega)
    unfold total at *
    rw [sumRange,Nat.zero_add]
    simp only [mixed,Nat.succ_mul] at prev ⊢
    split
    · omega
    next ne =>
      suffices h : sumRange (turn p) 0 t < sumRange (turn p) 0 (t+B) by unfold t at h; omega
      apply Nat.lt_of_not_ge
      intro z
      have same (l : Nat) (hl : l < B) : left p (t+l) = left p t := by
        induction l with
        | zero => rfl
        | succ l ih =>
          have n := up t (t+(l+1)) (by omega)
          have m := up (t+(l+1)+1) (t+B) (by omega)
          have nz : turn p (t+(l+1)) = 0 := by
            rw [sumRange,Nat.zero_add] at m
            omega
          unfold turn at nz
          rw [show t+(l+1)-1=t+l by omega] at nz
          split at nz <;> have := ih (by omega) <;> omega
      have straight (l : Nat) (hl : l ≤ B) :
          p t = p (t+l) + l * left p t := by
        induction l with
        | zero => simp
        | succ l ih =>
          have := same l hl
          have := moves (t+l) (by omega)
          have := ih (by omega)
          unfold left at *
          rw [Nat.succ_mul, ← Nat.add_assoc t l]
          omega
      apply ne
      have eq := straight B (by omega)
      by_cases live : 0 < B
      · have := moves t (by omega)
        by_cases stay : left p t = 0
        · rw [stay,Nat.mul_zero] at eq
          exact .inl eq
        have move : left p t = 1 := by unfold left at *; omega
        rw [move,Nat.mul_one] at eq
        exact .inr eq
      exact .inl (by rw [show B=0 by omega]; simp)


/-- A possible source of any positive cell at depth n with at most K
changes of direction. No restriction on the terminal column. -/
def Source (a : Nat → Nat) (n K j : Nat) : Prop :=
  ∃ i, 0 < d a n i ∧ leaf a n i = j ∧ total (turn (column a n i)) n ≤ K

private theorem lift {a : Nat → Nat} {n K j B M : Nat}
    (src : Source a n K j) (fit : M*B ≤ n) : ∃ p, Chain a p B M j ∧ total (mixed p B) M ≤ K := by
  obtain ⟨i,hot,origin,turns0⟩ := src
  let p := column a n i
  have step (t : Nat) (h : t < n) : p (t+1) ≤ p t ∧ p t ≤ p (t+1)+1 := by
    unfold p
    rw [restart a n i t 1 h]
    exact ⟨(leaf_bounds _ _ _).1, (leaf_bounds _ _ _).2.1⟩
  refine ⟨fun k => p (k*B),⟨?_,?_,?_⟩,Nat.le_trans (turns step B M fit) ?_⟩
  · simp only [Nat.zero_mul]
    exact origin
  · have le := (leaf_bounds (d a (M*B)) (n-M*B) i).2.2
    rw [← d_restart,Nat.add_sub_of_le fit] at le
    exact Nat.lt_of_lt_of_le hot le
  · intro k hk
    simp only [Nat.succ_mul]
    apply restart
    have := Nat.mul_le_mul_right B hk
    rw [Nat.succ_mul] at this
    exact Nat.le_trans this fit
  · have asc (j : Nat) (bj : j ≤ n) : total (turn p) j ≤ total (turn p) n := by
      obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le bj
      generalize n = n' at hl ⊢
      rw [hl]
      clear hl
      induction l with
      | zero => exact Nat.le_refl _
      | succ k ih => exact Nat.le_trans ih (Nat.le_add_right ..)
    exact Nat.le_trans (asc _ fit) turns0

open Classical in
noncomputable def count (a : Nat → Nat) (N n K : Nat) :=
  total (fun j => if Source a n K j then 1 else 0) N

theorem source_bound (a : Nat → Nat) (B M N n K : Nat) (hb : 0 < B) (fit : M*B ≤ n) :
    M * count a N n K ≤ K * count a N n K + total a N + M*(2*(N/B+1)) := by
  classical
  let w := fun j => if Source a n K j then 1 else 0
  have poss (j : Nat) : ∃ p, 0 < w j → Chain a p B M j ∧ total (mixed p B) M ≤ K := by
    by_cases hit : Source a n K j
    · obtain ⟨p,hp⟩ := lift hit fit
      exact ⟨p,fun _ => hp⟩
    refine ⟨fun _ => 0,?_⟩
    simp [w,hit]
  exact sparse (p:=fun j => Classical.choose (poss j)) hb
    (by intro j _; split <;> omega) (fun j _ => Classical.choose_spec (poss j))


theorem fraction (a : Nat → Nat) (B M N n K D : Nat)
    (hM : 0 < M) (hb : 0 < B) (fit : M*B ≤ n)
    (few : 2*K ≤ M) (space : 8*D*(N/B+1) ≤ N) (small : 4*D*total a N ≤ M*N) :
    D*count a N n K ≤ N := by
  let C := count a N n K
  have h := source_bound a B M N n K hb fit
  have w := Nat.mul_le_mul_right C few
  rw [Nat.mul_assoc] at w
  have hh : M*C ≤ 2 * total a N + 4 * (M*(N/B+1)) := by
    rw [Nat.mul_left_comm M 2] at h
    unfold C at *
    omega
  have e := Nat.mul_le_mul_left (2*D) hh
  have x := Nat.mul_le_mul_left M space
  rw [Nat.mul_add,← Nat.mul_assoc (2*D) 2,show 2*D*2=4*D by omega, ← Nat.mul_assoc (2*D) 4,
    show 2*D*4=8*D by omega,Nat.mul_left_comm (8*D) M, Nat.mul_left_comm (2*D) M,
    Nat.mul_assoc 2 D, Nat.mul_left_comm M 2] at e
  apply Nat.le_of_mul_le_mul_left _ hM
  change M*(D*C) ≤ _
  omega

theorem gapmass (N : Nat) : total (d nthPrime 1) N + 2 = nthPrime N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    have := nthPrime_lt_succ n
    unfold total at *
    rw [sumRange, Nat.zero_add]
    change _ + absDiff (nthPrime n) (nthPrime (n+1)) + 2 = _
    unfold absDiff
    omega

/-- Density zero among prime-gap indices of sources of any positive
depth-N cell with a sublinear turn allowance. -/
theorem prime_sparse (K : Nat → Nat)
    (few : ∀ C : Nat, ∃ J, ∀ N, J ≤ N → C*K N ≤ N) :
    ∀ D : Nat, ∃ J, ∀ N, J ≤ N → D*count (d nthPrime 1) N N (K N) ≤ N := by
  intro D
  let B := 16*(D+1)
  have bp : 0 < B := by unfold B; omega
  obtain ⟨J,good⟩ := few (2*B)
  refine ⟨J+B+2*(16*(8*B*D+1))^2,fun N large => ?_⟩
  let M := N/B
  have mp : 0 < M := Nat.div_pos (by omega) bp
  have fit : M*B ≤ N := Nat.div_mul_le_self _ _
  have cover : N ≤ 2*(M*B) := by
    have u := Nat.mod_lt N bp
    have v := Nat.div_add_mod N B
    rw [Nat.mul_comm B] at v
    have : B ≤ M*B := Nat.le_mul_of_pos_left _ mp
    change N ≤ 2*(N/B*B)
    unfold M at this
    omega
  apply fraction _ B M _ _ _ _ mp bp fit
  · apply (Nat.le_div_iff_mul_le bp).mpr
    have h := good N (by omega)
    rwa [Nat.mul_assoc,Nat.mul_comm B,← Nat.mul_assoc] at h
  · change 8*D*(M+1) ≤ N
    apply Nat.le_trans _ fit
    apply Nat.le_trans (Nat.mul_le_mul_left (8*D) (by omega : M+1≤2*M))
    rw [← Nat.mul_assoc, Nat.mul_comm M]
    apply Nat.mul_le_mul_right
    unfold B
    omega
  · have h := PrimeSpacingMass.subquadratic (8*B*D) N (by omega)
    have u := Nat.mul_le_mul_right N cover
    rw [← gapmass, Nat.mul_add,show 8*B*D=2*B*(4*D) by
      rw [show (8:Nat)=2*4 by decide]; ac_rfl] at h
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0<2) bp)
    rw [Nat.mul_assoc (2*B) (4*D)] at h
    rw [Nat.mul_assoc 2 (M*B),Nat.mul_comm M B,Nat.mul_assoc B,← Nat.mul_assoc] at u
    omega

end Conjecture.SparseOrigins
