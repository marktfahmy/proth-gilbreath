import Conjecture.AdaptivePersistence

namespace Conjecture.JumpProjection

open RootLyapunov PaletteProjection

/-- A jump viewed from the small, constant side. Either orientation
is allowed. The small value occupies the whole segment except y. -/
def Flat (a : Nat → Nat) (r x y : Nat) : Prop :=
  ∀ u, min x y ≤ u → u ≤ max x y → u ≠ y → d a r u = d a r x

/-- F is a height potential. A spatial charge is required only when a
positive plateau below q ends at a rise by a positive multiple of q. -/
def Pays (a F : Nat → Nat) (i t h : Nat) : Prop :=
  ∀ r x y q, h ≤ q → i ≤ min x y → max x y + r ≤ i+t →
    0 < d a r x → d a r x < q → Flat a r x y →
    q ∣ d a r y - d a r x → d a r x + q ≤ d a r y →
    absDiff x y + F q ≤ F (d a r y)

private theorem rem_eq {v x y : Nat} (div : v ∣ absDiff x y) : x%v = y%v := by
  unfold absDiff at div
  rcases Nat.le_total x y with le|ge
  · rw [Nat.sub_eq_zero_of_le le,Nat.zero_add] at div
    obtain ⟨m,hm⟩ := div
    have e : y=x+v*m := by omega
    simp [e]
  · rw [Nat.sub_eq_zero_of_le ge,Nat.add_zero] at div
    obtain ⟨m,hm⟩ := div
    have e : x=y+v*m := by omega
    simp [e]

private theorem nearest (a : Nat → Nat) (i t r x q : Nat)
    (lx : i ≤ x) (ux : x+r ≤ i+t)
    (notall : ¬ Band a q r i (i+t))
    (next : Band a q (r+1) i (i+t))
    (seed : ∃ j, i ≤ j ∧ j+r ≤ i+t ∧ q ≤ d a r j)
    (sm : d a r x ≤ q) :
    ∃ y, i ≤ y ∧ y+r ≤ i+t ∧ 0 < d a r x ∧ d a r x < q ∧
      Flat a r x y ∧ q ∣ d a r y - d a r x ∧ d a r x + q ≤ d a r y := by
  have same (u : Nat) (l : i ≤ u) (b : u+r ≤ i+t) :
      d a r u % q = d a r i % q := by
    induction u with
    | zero => rw [show i=0 by omega]
    | succ u ih =>
      by_cases e : i=u+1
      · rw [e]
      have g : q ∣ absDiff (d a r u) (d a r (u+1)) := next u (by omega) (by omega)
      exact (rem_eq g).symm.trans (ih (by omega) (by omega))
  have nz : d a r x % q ≠ 0 := by
    intro h
    apply notall
    intro j l u
    exact Nat.dvd_of_mod_eq_zero ((same j l u).trans ((same x lx ux).symm.trans h))
  have pos : 0 < d a r x := by
    by_cases z : d a r x = 0
    · simp [z] at nz
    · omega
  have lt : d a r x < q := by
    by_cases z : d a r x = q
    · simp [z] at nz
    · omega
  obtain ⟨j,jl,ju,large⟩ := seed
  obtain ⟨m,⟨y,yl,yu,ne,dist⟩,first⟩ := least_nat_witness
    (P := fun m => ∃ y, i ≤ y ∧ y+r ≤ i+t ∧ d a r y ≠ d a r x ∧ absDiff x y = m)
    ⟨_,j,jl,ju,by omega,rfl⟩
  have flat : Flat a r x y := by
    intro u l b e
    by_cases ok : d a r u = d a r x
    · exact ok
    have f := first (absDiff x u) ⟨u,by omega,by omega,ok,rfl⟩
    unfold absDiff at dist f
    omega
  have eq := (same y yl yu).trans ((same x lx ux).symm.trans (Nat.mod_eq_of_lt lt))
  have decomp := Nat.mod_add_div (d a r y) q
  have div : q ∣ d a r y - d a r x := ⟨d a r y / q, by omega⟩
  have big := Nat.le_of_dvd (by omega : 0 < d a r y - d a r x) div
  exact ⟨y,yl,yu,pos,lt,flat,div,by omega⟩

/-- Every raw coordinate in the cone can be served by a raw witness.
Only the potential of that witness pays for its displacement. -/
theorem project (a F : Nat → Nat) (i t h : Nat)
    (inc : ∀ u v, u ≤ v → F u ≤ F v)
    (pos : ∀ j, i ≤ j → j ≤ i+t → 0 < a j)
    (pay : Pays a F i t h) (hot : h ≤ d a t i) (_hp : 0 < h)
    (x : Nat) (xl : i ≤ x) (xu : x ≤ i+t) :
    ∃ y, i ≤ y ∧ y ≤ i+t ∧ d a t i ≤ a y ∧ absDiff x y + F (d a t i) ≤ F (a y) := by
  induction t using Nat.strongRecOn generalizing i x with
  | ind t ih =>
    let q := d a t i
    let good := fun r => Band a q r i (i+t)
    by_cases all : good 0
    · have b := Nat.le_of_dvd (pos x xl xu) (all x xl (by omega))
      refine ⟨x,xl,xu,b,?_⟩
      simpa [absDiff] using inc _ _ b
    have top : good t := by
      intro j l u
      rw [show j=i by omega]
      exact Nat.dvd_refl q
    obtain ⟨k,g,first⟩ := least_nat_witness (P := good) ⟨t,top⟩
    have kt := first t top
    cases k with
    | zero => exact False.elim (all g)
    | succ r =>
      have miss : ¬ good r := fun f => by have := first r f; omega
      let z := min x (i+t-r)
      have zl : i ≤ z := by unfold z; omega
      have zu : z+r ≤ i+t := by unfold z; omega
      have choose : ∃ y, i ≤ y ∧ y+r ≤ i+t ∧ q < d a r y ∧
          absDiff z y + F q ≤ F (d a r y) := by
        by_cases sm : d a r z ≤ q
        · have seed : ∃ j, i ≤ j ∧ j+r ≤ i+t ∧ q ≤ d a r j := by
            obtain ⟨l,u,v⟩ := GreedyFootprint.leaf_bounds (d a r) (t-r) i
            rw [← d_restart,show r+(t-r)=t by omega] at v
            exact ⟨_,l,by omega,v⟩
          obtain ⟨y,l,u,c,lt,f,dv,b⟩ := nearest a i t r z q zl zu miss g seed sm
          exact ⟨y,l,u,by omega,pay r z y q hot (by omega) (by omega) c lt f dv b⟩
        · exact ⟨z,zl,zu,by omega,by simpa [absDiff] using inc q _ (by omega : q ≤ d a r z)⟩
      obtain ⟨y,yl,yu,rise,cost⟩ := choose
      let w := max y (min x (y+r))
      have wl : y ≤ w := by unfold w; omega
      have wu : w ≤ y+r := by unfold w; omega
      have close : absDiff x w ≤ absDiff z y := by unfold absDiff z w; omega
      have sub : Pays a F y r h := by
        intro b u v p hp a1 a2
        exact pay b u v p hp (by omega) (by omega)
      obtain ⟨j,jl,ju,v,b⟩ := ih r (by omega) y
        (fun j l u => pos j (by omega) (by omega)) sub (Nat.le_trans hot (Nat.le_of_lt rise))
        w wl wu
      have tri : absDiff x j ≤ absDiff x w + absDiff w j := by unfold absDiff; omega
      change ∃ j, i ≤ j ∧ j ≤ i+t ∧ q ≤ a j ∧ absDiff x j + F q ≤ F (a j)
      exact ⟨j,by omega,by omega,by omega,by omega⟩

def capacity (F : Nat → Nat) (h u : Nat) : Nat :=
  if h ≤ u then 1+2*(F u-F h) else 0

/-- An upper tail of the raw distribution bounds the size of the
whole cone. This also works for nonlinear potentials F. -/
theorem tail_cover (a F : Nat → Nat) (i t h : Nat)
    (inc : ∀ u v, u ≤ v → F u ≤ F v)
    (pos : ∀ j, i ≤ j → j ≤ i+t → 0 < a j)
    (pay : Pays a F i t h) (hot : h ≤ d a t i) (hp : 0 < h) :
    t+1 ≤ sumRange (fun j => capacity F h (a j)) i (t+1) := by
  have count (n : Nat) : sumRange (fun _ => 1) i n = n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [sumRange,ih]
  conv => lhs; rw [← count (t+1)]
  apply Persistence.cover i (t+1) i (t+1) _ _
    (fun x y => h ≤ a y ∧ absDiff x y + F h ≤ F (a y))
  · intros; omega
  · intro x l u _
    obtain ⟨y,b,c,p,f⟩ := project a F i t h inc pos pay hot hp x l (by omega)
    have := inc _ _ hot
    exact ⟨y,b,by omega,by omega,by omega⟩
  · intro y _ _ x z _ _ _ _ _ p q
    rw [capacity, ite_eq_left p.1]
    have a1 := p.2
    have a2 := q.2
    unfold absDiff at a1 a2
    omega

/-- A one-sided weighted form for an anchored tip. Both potentials may
be nonlinear. Only runs with the higher neighbor on the right are used.
For example, W can vanish on a long initial segment of the base. -/
theorem anchored (a F W : Nat → Nat) (i t h : Nat)
    (inc : ∀ u v, u ≤ v → F u ≤ F v)
    (pos : ∀ j, i ≤ j → j ≤ i+t → 0 < a j)
    (pay : ∀ r x y q, h ≤ q → i ≤ x → x < y → y+r ≤ i+t →
      0 < d a r x → d a r x < q → Flat a r x y →
      q ∣ d a r y - d a r x → d a r x + q ≤ d a r y →
      W y + F q ≤ W x + F (d a r y))
    (hot : h ≤ d a t i) :
    ∃ j, i ≤ j ∧ j ≤ i+t ∧ d a t i ≤ a j ∧ W j + F (d a t i) ≤ W i + F (a j) := by
  induction t using Nat.strongRecOn generalizing i with
  | ind t ih =>
    let q := d a t i
    let good := fun r => Band a q r i (i+t)
    by_cases all : good 0
    · have b := Nat.le_of_dvd (pos i (by omega) (by omega)) (all i (by omega) (by omega))
      exact ⟨i,by omega,by omega,b,Nat.add_le_add_left (inc _ _ b) _⟩
    have top : good t := by
      intro j l u
      rw [show j=i by omega]
      exact Nat.dvd_refl q
    obtain ⟨k,g,first⟩ := least_nat_witness (P := good) ⟨t,top⟩
    have kt := first t top
    cases k with
    | zero => exact False.elim (all g)
    | succ r =>
      have miss : ¬ good r := fun f => by have := first r f; omega
      have step : ∃ y, i ≤ y ∧ y+r ≤ i+t ∧ q < d a r y ∧
          W y + F q ≤ W i + F (d a r y) := by
        by_cases sm : d a r i ≤ q
        · have seed : ∃ j, i ≤ j ∧ j+r ≤ i+t ∧ q ≤ d a r j := by
            obtain ⟨l,u,v⟩ := GreedyFootprint.leaf_bounds (d a r) (t-r) i
            rw [← d_restart,show r+(t-r)=t by omega] at v
            exact ⟨_,l,by omega,v⟩
          obtain ⟨y,l,u,c,lt,f,dv,b⟩ := nearest a i t r i q (by omega) (by omega) miss g seed sm
          have il : i < y := by
            apply Nat.lt_of_le_of_ne l
            intro e
            rw [← e] at b
            omega
          exact ⟨y,l,u,by omega,pay r i y q hot (by omega) il u c lt f dv b⟩
        · exact ⟨i,by omega,by omega,by omega,Nat.add_le_add_left (inc q _ (by omega)) _⟩
      obtain ⟨y,yl,yu,rise,cost⟩ := step
      obtain ⟨j,jl,ju,v,b⟩ := ih r (by omega) y
        (fun j l u => pos j (by omega) (by omega))
        (fun k x z p pl xl xz zu => pay k x z p pl (by omega) xz (by omega))
        (Nat.le_trans hot (Nat.le_of_lt rise))
      change ∃ j, i ≤ j ∧ j ≤ i+t ∧ q ≤ a j ∧ W j + F q ≤ W i + F (a j)
      exact ⟨j,by omega,by omega,by omega,by omega⟩

end Conjecture.JumpProjection
