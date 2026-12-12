import Conjecture.Wheel210

namespace Conjecture.WheelLaw

open Obstruction

/-- Genuine primes are allowed at every modulus. Beyond W they are already units. -/
def Eligible (W n : Nat) : Prop := IsPrime n ∨ Nat.Coprime n W

def Delayed (W C : Nat) : Prop :=
  ∀ N, ∃ (a : Nat → Nat) (s : Nat), N<s ∧ a 0=2 ∧ a 1=3 ∧
    (∀ i, Eligible W (a i)) ∧ (∀ i, a i<a (i+1) ∧ a (i+1)-a i≤C) ∧
    (∀ t, 1≤t → t<s → d a t 0=1) ∧ d a s 0≠1

/-- Every interval of J consecutive integers contains a unit. -/
def Covers (W J : Nat) : Prop :=
  ∀ b, ∃ j, 0<j ∧ j≤J ∧ Nat.Coprime (b+j) W

/-- The least interval length covering all starting residues. -/
noncomputable def jacobsthal (W : Nat) : Nat := by
  classical
  exact if h : ∃ J, Covers W J then Classical.choose (least_nat_witness h) else 0

def primorial : Nat → Nat
  | 0 => 1
  | i+1 => primorial i * nthPrime i

theorem jacobsthal_spec (W : Nat) (hw : 0<W) :
    Covers W (jacobsthal W) ∧ ∀ J, Covers W J → jacobsthal W ≤ J := by
  have ex : ∃ J, Covers W J := by
    refine ⟨W+1,fun b => ?_⟩
    have rem := Nat.mod_lt b hw
    have eq := Nat.mod_add_div b W
    let j := W+1-(b%W)
    refine ⟨j,by dsimp [j]; omega,by dsimp [j]; omega,?_⟩
    have val : b+j = 1 + (b/W+1)*W := by
      rw [Nat.succ_mul,Nat.mul_comm (b/W) W]; dsimp [j]; omega
    change Nat.gcd (b+j) W=1
    rw [val,Nat.gcd_add_mul_right_left,Nat.gcd_one_left]
  simpa [jacobsthal,ex] using Classical.choose_spec (least_nat_witness ex)

/-- Enlarging the cap and passing to a divisor of the modulus preserve every
delayed witness, including its precise first failed row. -/
theorem delayed_projection {V W C D : Nat} (dvd : V∣W) (cap : C≤D) (h : Delayed W C) :
    Delayed V D := by
  intro N
  obtain ⟨a,s,hn,h0,h1,sieve,bounds,safe,fail⟩ := h N
  refine ⟨a,s,hn,h0,h1,?_,fun i => ⟨(bounds i).1,Nat.le_trans (bounds i).2 cap⟩,safe,fail⟩
  intro i
  rcases sieve i with hp|hc
  · exact Or.inl hp
  · right
    have d := Nat.gcd_dvd_gcd_of_dvd_right (a i) dvd
    rw [hc.gcd_eq_one] at d
    exact Nat.eq_one_of_dvd_one d

/-- The cap has to cover all Jacobsthal gaps as well as the dynamical lower
bound inherited from the mod-30 wheel. This also bounds each explicit open
interval of nonunits without having to compute the maximal wheel gap. -/
theorem delayed_cap_lower {W C : Nat} (hw : 0<W) (dvd : 30∣W) (h : Delayed W C) :
    max 10 (jacobsthal W) ≤ C ∧
      ∀ b J, (∀ j, 0<j → j<J → ¬Nat.Coprime (b+j) W) → J≤C := by
  have ten : 10≤C := by
    apply Nat.le_of_not_gt
    intro small
    obtain ⟨a,s,hs,h0,h1,eligible,bounds,safe,fail⟩ :=
      delayed_projection dvd (Nat.le_refl C) h 10
    have sift (i : Nat) : Sifted 30 (a i) := by
      have ofUnit (unit : Nat.Coprime (a i) 30) : Sifted 30 (a i) := by
        right; right; right; right
        rw [← Nat.gcd_rec, Nat.gcd_comm]; exact unit
      rcases eligible i with hp|hu
      · rcases hp.2 (Nat.gcd (a i) 30) (Nat.gcd_dvd_left ..) with eq|eq
        · exact ofUnit eq
        · have d : a i ∣ 30 := by rw [←eq]; exact Nat.gcd_dvd_right ..
          have low := Nat.le_of_dvd (by decide : 0<30) d
          have cert : ∀ n : Fin 31, IsPrime n.val → Sifted 30 n.val := by decide
          exact cert ⟨a i,by omega⟩ hp
      · exact ofUnit hu
    have lower (i : Nat) : 3≤a (i+1) := by
      induction i with
      | zero => exact Nat.le_of_eq h1.symm
      | succ i ih => have := (bounds (i+1)).1; omega
    have odd (i : Nat) : a (i+1)%2=1 := by
      rcases sift (i+1) with e|e|e|e|u
      · have := lower i; omega
      · rw [e]
      · rw [e]
      · rw [e]
      · have cert : ∀ r : Fin 30, Nat.gcd r.val 30=1 → r.val%2=1 := by decide
        have p := cert ⟨a (i+1)%30,by omega⟩ u
        simpa only [Nat.mod_mod_of_dvd _ (by decide : 2∣30)] using p
    let g (i : Nat) := (a (i+2)-a (i+1))/2
    have gb (i : Nat) : 1≤g i ∧ g i≤4 := by
      have hb : a (i+1)<a (i+2) ∧ a (i+2)-a (i+1)≤C := bounds (i+1)
      have ho : a (i+2)%2=1 := odd (i+1)
      have := odd i; dsimp [g]; omega
    have rep : liftGap g = a := by
      funext i
      induction i with
      | zero => exact h0.symm
      | succ i ih =>
        cases i with
        | zero => exact h1.symm
        | succ i =>
          change liftGap g (i+1) + 2*g i = a (i+2)
          rw [ih]; have hb : a (i+1)<a (i+2) := (bounds (i+1)).1
          have ho : a (i+2)%2=1 := odd (i+1)
          have := odd i
          dsimp [g]; omega
    have all := Periodic.cap_eight_no_delayed_failure g gb
      (by simpa only [rep] using sift)
      (by rw [rep]; exact fun k hk le => safe k hk (by omega))
    rw [rep] at all
    exact fail (all s (by omega))
  obtain ⟨a,_,_,h0,_,sieve,bounds,_,_⟩ := h 0
  have lower (i : Nat) : i≤a i := by
    induction i with
    | zero => omega
    | succ i ih => have := (bounds i).1; omega
  have cover : Covers W C := by
    intro b
    let x := b+2*W
    have root : 2≤x := by dsimp [x]; omega
    obtain ⟨j,gt,least⟩ := least_nat_witness (P := fun i => x<a i)
      ⟨x+1,by have := lower (x+1); omega⟩
    cases j with
    | zero => omega
    | succ i =>
      have pre : a i≤x := by
        apply Nat.le_of_not_gt; intro hi
        have := least i hi; omega
      have gap := (bounds i).2
      let d := a (i+1)-x
      have hu : Nat.Coprime (a (i+1)) W := by
        rcases sieve (i+1) with hp|cop
        · rcases hp.2 (Nat.gcd (a (i+1)) W) (Nat.gcd_dvd_left ..) with e|e
          · exact e
          · have dv : a (i+1)∣W := by rw [←e]; exact Nat.gcd_dvd_right ..
            have := Nat.le_of_dvd hw dv
            dsimp [x] at gt; omega
        · exact cop
      refine ⟨d,by dsimp [d]; omega,by dsimp [d]; omega,?_⟩
      have eq : a (i+1)=(b+d)+2*W := by dsimp [d,x] at *; omega
      change Nat.gcd (a (i+1)) W = 1 at hu
      rwa [eq,Nat.gcd_add_mul_right_left] at hu
  refine ⟨Nat.max_le.mpr ⟨ten,(jacobsthal_spec W hw).2 C cover⟩,?_⟩
  intro b J hole
  obtain ⟨j,pos,ub,hunit⟩ := cover b
  apply Nat.le_of_not_gt
  intro lt
  exact hole j pos (by omega) hunit

/-- Every primorial from 2·3·5 onward satisfies the combined lower bound;
its failure witnesses descend to each earlier primorial at the same cap. -/
theorem primorial_law (k C : Nat) (hk : 3≤k) (h : Delayed (primorial k) C) :
    max 10 (jacobsthal (primorial k))≤C ∧
      ∀ i, i≤k → Delayed (primorial i) C := by
  have pos (n : Nat) : 0<primorial n := by
    induction n with
    | zero => decide
    | succ n ih => exact Nat.mul_pos ih (by have := (nthPrime_prime n).1; omega)
  have divides (i j : Nat) (le : i≤j) : primorial i∣primorial j := by
    induction j with
    | zero => rw [show i=0 by omega]; exact Nat.dvd_refl _
    | succ j ih =>
      rcases Nat.lt_or_eq_of_le le with lt|rfl
      · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_right ..)
      · exact Nat.dvd_refl _
  have p2 : nthPrime 2=5 := by
    have lo : 3<nthPrime 2 := by simpa [nthPrime_one] using nthPrime_lt_succ 1
    have hi : nthPrime 2≤5 := (nextPrime_spec (nthPrime 1)).2 5
      ⟨by rw [nthPrime_one]; decide,by decide⟩
    have odd : nthPrime 2%2=1 := prime_tail_odd 1
    omega
  have start : primorial 3=30 := by simp [primorial,p2,nthPrime_zero,nthPrime_one]
  have d := divides 3 k hk
  rw [start] at d
  exact ⟨(delayed_cap_lower (pos k) d h).1, fun i le =>
    delayed_projection (divides i k le) (Nat.le_refl C) h⟩

/-- The general Jacobsthal lower bound is attained at the fourth primorial,
in the genuine-prime exception model. -/
theorem equality_at_210 (C : Nat) :
    jacobsthal 210=10 ∧ (Delayed 210 C ↔ jacobsthal 210≤C) := by
  have h10 : Delayed 210 10 := by
    intro N
    obtain ⟨a,s,hn,h0,h1,sieve,bounds,safe,fail⟩ := (Wheel210.delayed_cap_iff 10).mpr (by decide) N
    refine ⟨a,s,hn,h0,h1,?_,bounds,safe,fail⟩
    intro i
    rcases sieve i with e|e|e|e|u
    · left; rw [e]; decide
    · left; rw [e]; decide
    · left; rw [e]; decide
    · left; rw [e]; decide
    · right; rw [←Nat.gcd_rec,Nat.gcd_comm] at u; exact u
  have general {c : Nat} (h : Delayed 210 c) : max 10 (jacobsthal 210)≤c :=
    (delayed_cap_lower (by decide) (by decide : 30∣210) h).1
  have eq : jacobsthal 210=10 := by
    have ub := general h10
    obtain ⟨j,pos,small,cp⟩ := (jacobsthal_spec 210 (by decide)).1 1
    have cut : ∀ j : Fin 10, 0<j.val → ¬Nat.Coprime (1+j.val) 210 := by decide
    have high : 10≤j := Nat.le_of_not_gt (fun lt => cut ⟨j,lt⟩ pos cp)
    omega
  exact ⟨eq, fun h => (Nat.max_le.mp (general h)).2,
    fun h => delayed_projection (Nat.dvd_refl _) (eq ▸ h) h10⟩

end Conjecture.WheelLaw
