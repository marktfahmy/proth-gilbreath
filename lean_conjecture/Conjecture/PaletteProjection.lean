import Conjecture.GreedyFootprint
import Conjecture.Extremal

namespace Conjecture.PaletteProjection

/-- Every fitting interval of L sites contains a nonzero value. -/
def Live (a : Nat → Nat) (S L : Nat) : Prop :=
  ∀ r i, r+i+L ≤ S+1 → ∃ j, i ≤ j ∧ j < i+L ∧ 0 < d a r j

/-- A band at row r inside the raw interval [i,e]. -/
def Band (a : Nat → Nat) (q r i e : Nat) : Prop :=
  ∀ j, i ≤ j → j+r ≤ e → q ∣ d a r j

private theorem lift_band {a : Nat → Nat} {q r i e : Nat} (b : Band a q r i e)
    (t : Nat) (le : r ≤ t) : Band a q t i e := by
  induction t with
  | zero => rwa [show r = 0 by omega] at b
  | succ t ih =>
    by_cases eq : r = t+1
    · rwa [← eq]
    intro j l h
    have x := ih (by omega) j l (by omega)
    have y := ih (by omega) (j+1) (by omega) (by omega)
    exact Nat.dvd_add (Nat.dvd_sub x y) (Nat.dvd_sub y x)

private theorem shared {q x y : Nat} (h : q ∣ absDiff x y) : q ∣ x ↔ q ∣ y := by
  unfold absDiff at h
  by_cases le : x ≤ y
  · rw [Nat.sub_eq_zero_of_le le, Nat.zero_add] at h
    exact ⟨fun hx => by simpa [Nat.sub_add_cancel le] using Nat.dvd_add h hx,
      fun hy => by simpa [Nat.sub_sub_self le] using Nat.dvd_sub hy h⟩
  · have yl : y ≤ x := by omega
    rw [Nat.sub_eq_zero_of_le yl, Nat.add_zero] at h
    exact ⟨fun hx => by simpa [Nat.sub_sub_self yl] using Nat.dvd_sub hx h, fun hy => by
      simpa [Nat.sub_add_cancel yl] using Nat.dvd_add h hy⟩

private theorem seed (a : Nat → Nat) (r t i : Nat) (le : r ≤ t) :
    ∃ j, i ≤ j ∧ j+r ≤ i+t ∧ d a t i ≤ d a r j := by
  obtain ⟨u,v,h⟩ := GreedyFootprint.leaf_bounds (d a r) (t-r) i
  rw [← d_restart, show r+(t-r)=t by omega] at h
  exact ⟨_,u,by omega,h⟩

private theorem near_seed {a : Nat → Nat} {S L t i b : Nat} (live : Live a S L)
    (fit : t+i ≤ S) (le : b ≤ t) (hot : 0 < d a t i) (x : Nat)
    (lx : i ≤ x) (hx : x+b ≤ i+t) :
    ∃ j, i ≤ j ∧ j+b ≤ i+t ∧ x < j+L ∧ j < x+L ∧ 0 < d a b j := by
  by_cases wide : b+L ≤ t+1
  · let p := min x (i+t+1-(b+L))
    obtain ⟨j, l, h, pos⟩ := live b p (by unfold p; omega)
    unfold p at l h
    exact ⟨j,by omega,by omega,by omega,by omega,pos⟩
  · obtain ⟨j,l,h,v⟩ := seed a b t i le
    exact ⟨j,l,h,by omega,by omega,by omega⟩

/-- Either the base is divisible or the first loss of divisibility
encounters a larger entry near every requested position of that row. -/
theorem fracture {a : Nat → Nat} {S L : Nat} (live : Live a S L)
    (t i b : Nat) (fit : t+i ≤ S) (le : b ≤ t) (hot : 0 < d a t i) :
    Band a (d a t i) b i (i+t) ∨
    ∃ r, b ≤ r ∧ r < t ∧ Band a (d a t i) (r+1) i (i+t) ∧
      ∀ x, i ≤ x → x+r ≤ i+t →
        ∃ y, i ≤ y ∧ y+r ≤ i+t ∧ x ≤ y+L ∧ y ≤ x+L ∧ d a t i < d a r y := by
  let q := d a t i
  let good := fun r => Band a q r i (i+t)
  have top : good t := by
    intro j l h
    rw [show j=i by omega]
    exact Nat.dvd_refl _
  by_cases ok : good b
  · exact .inl ok
  have ex : ∃ r, b ≤ r ∧ r < t ∧ ¬good r ∧ good (r+1) := by
    suffices ∀ m, b ≤ m → m ≤ t → good m →
        ∃ r, b ≤ r ∧ r < t ∧ ¬good r ∧ good (r+1) from this t le (by omega) top
    intro m
    induction m with
    | zero => intro _ _ yes; exact False.elim (ok (by rwa [show b=0 by omega]))
    | succ m ih =>
      intro bm mt gm
      by_cases eq : b=m+1
      · exact False.elim (ok (eq.symm ▸ gm))
      by_cases g : good m
      · exact ih (by omega) (by omega) g
      exact ⟨m,by omega,by omega,g,gm⟩
  obtain ⟨r,br,rt,miss,next⟩ := ex
  have equiv : ∀ j, i ≤ j → j+r ≤ i+t → (q ∣ d a r i ↔ q ∣ d a r j) := by
    intro j
    induction j with
    | zero => intro _ _; rw [show i=0 by omega]
    | succ j ih =>
      intro lo hi
      by_cases e : i=j+1
      · rw [e]
      exact (ih (by omega) (by omega)).trans (shared (next j (by omega) (by omega)))
  have pos (j : Nat) (lo : i ≤ j) (hi : j+r ≤ i+t) : 0 < d a r j := by
    apply Nat.pos_of_ne_zero
    intro z
    have hit := (equiv j lo hi).mpr (by rw [z]; exact Nat.dvd_zero _)
    exact miss (fun k l h => (equiv k l h).mp hit)
  refine .inr ⟨r,br,rt,next,?_⟩
  intro x l h
  obtain ⟨j,jl,jh,xj,jx,val⟩ := near_seed live fit rt hot (min x (i+t-(r+1)))
    (by omega) (by omega)
  have dif := Nat.le_of_dvd val (next j jl jh)
  have pl := pos j jl (by omega)
  have pr := pos (j+1) (by omega) (by omega)
  change d a t i ≤ absDiff (d a r j) (d a r (j+1)) at dif
  unfold absDiff at dif
  by_cases e : d a r j < d a r (j+1)
  · exact ⟨j+1, by omega, by omega, by omega, by omega, by omega⟩
  · exact ⟨j, jl, by omega, by omega, by omega, by omega⟩


/-- With k units of headroom, any prescribed base position can be
approached within (k+1)L by a site at least as high as the tip. -/
theorem project {a : Nat → Nat} {S L H : Nat} (live : Live a S L)
    (b t i k : Nat) (cap : ∀ r j, b ≤ r → i ≤ j → j+r ≤ i+t → d a r j ≤ H)
    (fit : t+i ≤ S) (le : b ≤ t) (hot : 0 < d a t i) (room : H ≤ d a t i+k)
    (x : Nat) (lo : i ≤ x) (hi : x+b ≤ i+t) :
    ∃ y, i ≤ y ∧ y+b ≤ i+t ∧ x ≤ y+(k+1)*L ∧ y ≤ x+(k+1)*L ∧
      d a t i ≤ d a b y := by
  induction k using Nat.strongRecOn generalizing t i x with
  | ind k ih =>
    rw [Nat.succ_mul]
    rcases fracture live t i b fit le hot with all | ⟨r,br,rt,_,near⟩
    · obtain ⟨y,l,h,lx,hx,p⟩ := near_seed live fit le hot x lo hi
      exact ⟨y,l,h,by omega,by omega,Nat.le_of_dvd p (all y l h)⟩
    · obtain ⟨y,yl,yh,y1,y2,up⟩ := near (min x (i+t-r)) (by omega) (by omega)
      have lim := cap r y br yl yh
      let z := max y (min x (y+r-b))
      have lz : y ≤ z := by unfold z; omega
      have hz : z+b ≤ y+r := by unfold z; omega
      obtain ⟨w,wl,wh,w1,w2,wv⟩ := ih (k-1) (by omega) r y
        (fun u j hu hj he => cap u j hu (by omega) (by omega))
        (by omega) br (by omega) (by omega) z lz hz
      rw [show k-1+1=k by omega] at w1 w2
      unfold z at w1 w2
      exact ⟨w,by omega,by omega,by omega,by omega,by omega⟩

/-- Find a wide divisible interval at some row between b and t.
The extracted interval contains W+1 sites. -/
theorem plateau {a : Nat → Nat} {S L H : Nat} (live : Live a S L)
    (b t i k W : Nat) (cap : ∀ r j, b ≤ r → i ≤ j → j+r ≤ i+t → d a r j ≤ H)
    (fit : t+i ≤ S) (hot : 0 < d a t i) (room : H ≤ d a t i+k)
    (span : b+(k+1)*W ≤ t) :
    ∃ q r j, d a t i ≤ q ∧ b ≤ r ∧ r ≤ t ∧ i ≤ j ∧ j+r+W ≤ i+t ∧
      Band a q r j (j+r+W) := by
  induction k using Nat.strongRecOn generalizing t i with
  | ind k ih =>
    rw [Nat.succ_mul] at span
    rcases fracture live t i b fit (by omega) hot with all | ⟨r,br,rt,band,near⟩
    · exact ⟨_,b,i,Nat.le_refl _,by omega,by omega,by omega,by omega,
        fun j l h => all j l (by omega)⟩
    · by_cases wide : r+1+W ≤ t
      · exact ⟨_,r+1,i,Nat.le_refl _,by omega,by omega,by omega,by omega,
          fun j l h => band j l (by omega)⟩
      obtain ⟨y,yl,yh,_,_,up⟩ := near i (by omega) (by omega)
      have lim := cap r y br yl yh
      obtain ⟨q,u,j,qv,bu,ur,yj,fit',all⟩ := ih (k-1) (by omega) r y
        (fun v l hv hl he => cap v l hv (by omega) (by omega))
        (by omega) (by omega) (by omega) (by rw [show k-1+1=k by omega]; omega)
      exact ⟨q,u,j,by omega,bu,by omega,by omega,by omega,all⟩


private theorem only_multiple {q x : Nat} (dvd : q ∣ x) (pos : 0 < x) (small : x < 2*q) :
    x = q := by
  obtain ⟨v,rfl⟩ := dvd
  by_cases h : 2 ≤ v
  · have := Nat.mul_le_mul_left q h
    rw [Nat.mul_comm q 2] at this
    omega
  have nz : v ≠ 0 := by intro z; rw [z,Nat.mul_zero] at pos; omega
  rw [show v=1 by omega,Nat.mul_one]

/-- A vertical interface at J, viewed from its left. -/
private theorem outside {a : Nat → Nat} {S L H r J W q start : Nat}
    (live : Live a S L) (wall : Band a q r J (J+r+W))
    (border : ¬ q ∣ d a r (J-1)) (high : H < 2*q)
    (cap : ∀ u j, r ≤ u → start ≤ j → j+u ≤ J+r+W → d a u j ≤ H)
    (t i k : Nat) (base : start ≤ i) (fit : i+t ≤ S) (top : H < 2*d a t i) (room : H ≤ d a t i+k)
    (left : i+k*L < J) (time : r+(k+1)*(J-i+L) ≤ t)
    (endp : t+L ≤ r+W) : False := by
  induction k using Nat.strongRecOn generalizing t i with
  | ind k ih =>
    rw [Nat.succ_mul] at time
    let b := t-(J-i+L)
    have rb : r ≤ b := by unfold b; omega
    have bt : b ≤ t := by unfold b; omega
    rcases fracture live t i b (by omega) bt (by omega) with all | ⟨v,bv,vt,_,near⟩
    · have edgeMiss : ∀ z, r ≤ z → z ≤ b → ¬ q ∣ d a z (J-1) := by
        intro z
        induction z with
        | zero => intro _ _; rwa [show r=0 by omega] at border
        | succ z rec =>
          intro l h
          by_cases eq : r=z+1
          · rwa [← eq]
          have ent := lift_band wall z (by omega) J (by omega) (by omega)
          intro step
          rw [d, show J-1+1=J by omega] at step
          exact rec (by omega) (by omega) ((shared step).mpr ent)
      obtain ⟨y,l,h,pos⟩ := live b J (by unfold b; omega)
      have one := lift_band wall b rb y l (by omega)
      have two := all y (by omega) (by unfold b; omega)
      have bound := cap b y rb (by omega) (by omega)
      have eq : q = d a t i :=
        (only_multiple one pos (by omega)).symm.trans (only_multiple two pos (by omega))
      exact edgeMiss b rb (by omega) (by rw [eq]; exact all _ (by omega) (by unfold b; omega))
    · obtain ⟨y,l,h,_,hy,up⟩ := near i (by omega) (by omega)
      have bound := cap v y (by omega) (by omega) (by omega)
      have kp : 0 < k := by omega
      have lprev : i+(k-1)*L+L < J := by
        rw [Nat.add_assoc, ← Nat.succ_mul, show (k-1).succ=k by omega]
        exact left
      have dec := Nat.mul_le_mul_left k (show J-y+L ≤ J-i+L by omega)
      apply ih (k-1) (by omega) v y (by omega) (by omega) (by omega) (by omega) (by omega) _ (by omega)
      rw [show k-1+1=k by omega]
      unfold b at bv
      omega


/-- Project a super-half tip onto a single scheduled row. All cells of
the stated interior interval then use one common zero-or-q palette. -/
theorem scheduled_palette {a : Nat → Nat} {S L H : Nat} (live : Live a S L)
    (lp : 0 < L) (b t i B W A : Nat) (rad : B = (H+1)*L)
    (size : W = (H+1)*(4*B+L)+L) (delay : A = (H+1)*W)
    (cap : ∀ r j, b ≤ r → i ≤ j → j+r ≤ i+t → d a r j ≤ H)
    (fit : t+i ≤ S) (hot : H < 2*d a t i) (span : b+A ≤ t) :
    ∃ q, d a t i ≤ q ∧
      ∀ x, i+2*B ≤ x → x+b+2*A+B ≤ i+t →
        d a (b+A) x = 0 ∨ d a (b+A) x = q := by
  have ll : H*L+L=B := by rw [rad, Nat.succ_mul]
  have width : L ≤ W := by omega
  have wa : W ≤ A := by rw [delay,Nat.succ_mul]; omega
  obtain ⟨y,yl,yh,y1,y2,yv⟩ := project live (b+A) t i H
    (fun v j hv hj he => cap v j (by omega) hj he)
    fit span (by omega) (by omega) (i+t-(b+A)) (by omega) (by omega)
  rw [← rad] at y1
  obtain ⟨q,r,j,ge,br,ra,yj,jh,wall⟩ := plateau live b (b+A) y H W
    (fun v k hv hk he => cap v k hv (by omega) (by omega))
    (by omega) (by omega) (by omega) (by omega)
  let good (z : Nat) := i ≤ z ∧ z ≤ j ∧ Band a q r z (j+r+W)
  obtain ⟨J,⟨ij,jj,full⟩,least⟩ :=
    least_nat_witness (P := good) ⟨j,by omega,by omega,wall⟩
  have near : J ≤ i+2*B := by
    apply Nat.le_of_not_gt
    intro far
    have edge : ¬q ∣ d a r (J-1) := by
      intro ok
      have less : good (J-1) := by
        refine ⟨by omega,by omega,?_⟩
        intro c lo hi
        by_cases e : c=J-1
        · rwa [e]
        exact full c (by omega) hi
      have := least _ less
      omega
    obtain ⟨z,zl,zh,z1,z2,zv⟩ := project live (r+W-L) t i H
      (fun v k hv hk he => cap v k (by omega) hk he) fit
      (by omega) (by omega) (by omega) (J-2*B) (by omega) (by omega)
    rw [← rad] at z1 z2
    have sub : Band a q r J (J+r+W) := fun k l h => full k l (by omega)
    have len := Nat.mul_le_mul_left (H+1) (show J-z+L ≤ 4*B+L by omega)
    exact outside live sub edge (by omega) (start := i)
      (fun v k hv hk he => cap v k (by omega) hk (by omega))
      (r+W-L) z H zl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨q,by omega,?_⟩
  intro x lo hi
  have dvd := lift_band full (b+A) ra x (by omega) (by omega)
  have bound := cap (b+A) x (by omega) (by omega) (by omega)
  by_cases e : d a (b+A) x = 0
  · exact .inl e
  · exact .inr (only_multiple dvd (by omega) (by omega))


/-- A schedule of local tests. Starting at row b and width D in steps,
each test cuts the amplitude bound in half. At the end width F remains. -/
def Tests (a : Nat → Nat) (L z F : Nat) : Nat → Nat → Nat → Prop
  | 0, _, D => F ≤ D
  | m+1, b, D =>
    let H := 2^(m+1)
    let B := (H+1)*L
    let A := (H+1)*((H+1)*(4*B+L)+L)
    ∃ E s, E+s ≤ D ∧ A ≤ s ∧
      (∀ q, H < 2*q → ∃ x, z+E+2*B ≤ x ∧ x+2*A+B ≤ z+s ∧
        d a (b+A) x ≠ 0 ∧ d a (b+A) x ≠ q) ∧
      Tests a L z F m (b+s) E

private theorem reduce {a : Nat → Nat} {S L z F : Nat}
    (live : Live a S L) (lp : 0 < L)
    (m b D : Nat) (fit : z+b+D ≤ S) (plan : Tests a L z F m b D)
    (cap : ∀ x, z ≤ x → x ≤ z+D → d a b x ≤ 2^m) :
    ∃ t, z+t+F ≤ S ∧ ∀ x, z ≤ x → x ≤ z+F → d a t x ≤ 1 := by
  induction m generalizing b D with
  | zero =>
    rw [Tests] at plan
    exact ⟨b,by omega,fun x l h => cap x l (by omega)⟩
  | succ m ih =>
    let H := 2^(m+1)
    let B := (H+1)*L
    let W := (H+1)*(4*B+L)+L
    let A := (H+1)*W
    rw [Tests] at plan
    obtain ⟨E,s,small,delay,test,rest⟩ := plan
    change A ≤ s at delay
    change ∀ q, H < 2*q → ∃ x, z+E+2*B ≤ x ∧ x+2*A+B ≤ z+s ∧
      d a (b+A) x ≠ 0 ∧ d a (b+A) x ≠ q at test
    refine ih (b+s) E (by omega) rest ?_
    intro i il ihigh
    apply Nat.le_of_not_gt
    intro bad
    have hot : H < 2*d a (b+s) i := by unfold H; rw [Nat.pow_succ]; omega
    have inside (r j : Nat) (rb : b ≤ r) (lo : i ≤ j) (hi : j+r ≤ i+(b+s)) :
        d a r j ≤ H := by
      have ub := cone_cap (d a b) (r-b) j H (fun k l h => cap k (by omega) (by omega))
      rw [← d_restart, show b+(r-b)=r by omega] at ub
      exact ub
    obtain ⟨q,ge,all⟩ := scheduled_palette live lp b (b+s) i B W A rfl rfl rfl
      inside (by omega) hot (by omega)
    obtain ⟨x,l,h,nz,ne⟩ := test q (by omega)
    exact (all x (by omega) (by omega)).elim nz ne

/-- Only one nested schedule is needed anywhere inside the raw word.
Zero exclusion and the raw bound are global. -/
theorem sparse_inverse {a : Nat → Nat} {S L z D m : Nat}
    (live : Live a S L) (lp : 0 < L) (fit : z+D ≤ S)
    (plan : Tests a L z (2*((2^m+1)*L)) m 0 D)
    (raw : ∀ j, j ≤ S → a j ≤ 2^m) : d a S 0 ≤ 1 := by
  obtain ⟨t,span,safe⟩ := reduce live lp m 0 D (by omega) plan
    (fun j _ h => raw j (by omega))
  apply Nat.le_of_not_gt
  intro hot
  have cap (r j : Nat) (_ : t ≤ r) (_ : 0 ≤ j) (h : j+r ≤ 0+S) : d a r j ≤ 2^m :=
    cone_cap a r j _ (fun k _ hi => raw k (by omega))
  obtain ⟨y,_,_,l,h,up⟩ := project live t S 0 (2^m) cap (by omega)
    (by omega) (by omega) (by omega) (z+(2^m+1)*L) (by omega) (by omega)
  have := safe y (by omega) (by omega)
  omega

end Conjecture.PaletteProjection
