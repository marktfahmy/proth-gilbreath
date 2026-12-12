import Conjecture.ShallowWheel
import Conjecture.ShallowPrimes

namespace Conjecture.SharpConstellations

open ShallowPrimes

def Admissible (S : List Nat) : Prop :=
  ∀ q, IsPrime q → ∃ c, c<q ∧ ∀ s, s∈S → s%q ≠ c

/-- Sift the selected offsets by any prescribed wheel and cover all the other
offsets with proper prime divisors. The remaining positive linear forms on
the resulting arithmetic progression are still jointly admissible. -/
theorem exact_pattern_progression (S : List Nat) (span W lower : Nat) (hw : 0<W)
    (width : ∀ s, s∈S → s≤span) (adm : Admissible S) :
    ∃ b M, lower<b ∧ 0<M ∧ W∣M ∧
      (∀ n s, s∈S → Nat.Coprime (b+n*M+s) M) ∧
      (∀ n z, z≤span → z∉S → ¬IsPrime (b+n*M+z)) ∧
      ∀ q, IsPrime q → ∃ n, ∀ s, s∈S → ¬q∣(b+n*M+s) := by
  classical
  have cancel (t s z q : Nat) (hs : q∣t+s) (hz : q∣t+z) : s%q=z%q := by
    obtain ⟨l,hl⟩ := hs
    obtain ⟨k,hk⟩ := hz
    apply Nat.mod_eq_mod_iff.mpr
    refine ⟨k,l,?_⟩
    rw [Nat.mul_comm k q, Nat.mul_comm l q]; omega
  have unit (x q : Nat) (hp : IsPrime q) (miss : ¬q∣x) : Nat.Coprime x q := by
    rcases hp.2 (Nat.gcd x q) (Nat.gcd_dvd_right ..) with h|h
    · exact h
    · exact False.elim (miss (h ▸ Nat.gcd_dvd_left x q))
  have shift (b j M s : Nat) (h : Nat.Coprime (b+s) M) : Nat.Coprime (b+j*M+s) M := by
    change Nat.gcd (b+j*M+s) M=1
    rw [show b+j*M+s=b+s+j*M by omega,Nat.gcd_add_mul_right_left]
    exact h
  have fit (w : Nat) (pos : 0<w) : ∃ t, ∀ s, s∈S → Nat.Coprime (t+s) w := by
    induction w using Nat.strongRecOn with
    | ind w ih =>
      by_cases tiny : w=1
      · exact ⟨0,fun s _ => by subst w; exact Nat.coprime_one_right _⟩
      obtain ⟨q,hq,v,rfl⟩ := prime_divisor_exists w (by omega)
      have vpos : 0<v := by cases v <;> simp_all
      have lt : v<q*v := by simpa using Nat.mul_lt_mul_of_pos_right (show 1<q from hq.1) vpos
      obtain ⟨t,good⟩ := ih v lt vpos
      by_cases repeatPrime : q∣v
      · refine ⟨t,fun s hs => ?_⟩
        have cop := good s hs
        have d := Nat.gcd_dvd_gcd_of_dvd_right (t+s) repeatPrime
        rw [cop.gcd_eq_one] at d
        exact (show Nat.Coprime (t+s) q from Nat.eq_one_of_dvd_one d).mul_right cop
      obtain ⟨c,hc,miss⟩ := adm q hq
      obtain ⟨j,_,hit⟩ := prime_grid_hit (t+c) v q 0 hq repeatPrime (by have := hq.1; omega)
      let u := t+j*v
      have div : q∣u+c := Nat.dvd_of_mod_eq_zero (by
        rw [show u+c=(t+c)+j*v by dsimp [u]; omega]; exact hit)
      refine ⟨u,fun s hs => (unit (u+s) q hq ?_).mul_right (shift t j v s (good s hs))⟩
      intro bad
      exact miss s hs ((cancel u s c q bad div).trans (Nat.mod_eq_of_lt hc))
  let Ready (k : Nat) := ∃ b M, lower<b ∧ 0<M ∧ W∣M ∧
    (∀ s, s∈S → Nat.Coprime (b+s) M) ∧
    ∀ n z, z<k → z∉S → ¬IsPrime (b+n*M+z)
  have progress (k : Nat) (hk : k≤span+1) : Ready k := by
    induction k with
    | zero =>
      obtain ⟨t,fitW⟩ := fit W hw
      refine ⟨t+(lower+1)*W,W,?_,hw,Nat.dvd_refl _,fun s hs => shift t _ W s (fitW s hs),?_⟩
      · have := Nat.le_mul_of_pos_right (lower+1) hw; omega
      · intro n z hz; omega
    | succ k ih =>
      obtain ⟨b,M,lb,pos,dvd,old,covered⟩ := ih (by omega)
      by_cases mem : k∈S
      · refine ⟨b,M,lb,pos,dvd,old,fun n z hz hn => covered n z ?_ hn⟩
        by_cases e : z=k
        · exact False.elim (hn (e ▸ mem))
        · omega
      obtain ⟨q,large,hq⟩ := prime_gt_exists (max M span)
      have qM : M<q := by omega
      have qz : span<q := by omega
      have cop : ¬q∣M := fun d => Nat.not_le_of_gt qM (Nat.le_of_dvd pos d)
      obtain ⟨j,_,hit⟩ := prime_grid_hit (b+k) M q 0 hq cop (by have := hq.1; omega)
      let b' := b+(j+q)*M
      have initial : q∣(b+j*M+k) := Nat.dvd_of_mod_eq_zero (by
        rw [show b+j*M+k=(b+k)+j*M by omega]; exact hit)
      have chosen : q∣b'+k := by
        rw [show b'+k=(b+j*M+k)+q*M by dsimp [b']; rw [Nat.add_mul]; omega]
        exact Nat.dvd_add initial (Nat.dvd_mul_right ..)
      have big : q<b' := by
        have := Nat.le_mul_of_pos_right (j+q) pos; dsimp [b']; omega
      have lift (n z : Nat) : b'+n*(q*M)+z=b+(j+q+n*q)*M+z := by
        dsimp [b']; rw [Nat.add_mul (j+q),Nat.mul_assoc n q M]; omega
      refine ⟨b',q*M,by dsimp [b']; omega,Nat.mul_pos (by omega) pos,
        Nat.dvd_trans dvd (Nat.dvd_mul_left ..),?_,?_⟩
      · intro s hs
        refine (unit (b'+s) q hq ?_).mul_right (shift b (j+q) M s (old s hs))
        intro hd
        have he := cancel b' s k q hd chosen
        rw [Nat.mod_eq_of_lt (by have := width s hs; omega),Nat.mod_eq_of_lt (by omega)] at he
        exact mem (he ▸ hs)
      · intro n z hz absent
        by_cases e : z=k
        · subst z
          have hd : q∣b'+n*(q*M)+k := by
            rw [show b'+n*(q*M)+k=(b'+k)+n*(q*M) by omega]
            exact Nat.dvd_add chosen (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right ..) _)
          intro hp
          have e := hp.2 q hd
          have := hq.1; omega
        · rw [lift]; exact covered _ z (by omega) absent
  obtain ⟨b,M,lb,pos,dvd,sites,covered⟩ := progress (span+1) (Nat.le_refl _)
  refine ⟨b,M,lb,pos,dvd,fun n s hs => shift b n M s (sites s hs),
    fun n z hz => covered n z (by omega),?_⟩
  intro q hq
  by_cases divides : q∣M
  · refine ⟨0,fun s hs bad => ?_⟩
    simp only [Nat.zero_mul,Nat.add_zero] at bad
    have conflict := Nat.dvd_gcd bad divides
    rw [(sites s hs).gcd_eq_one] at conflict
    have := Nat.le_of_dvd (by decide : 0<1) conflict
    have := hq.1; omega
  · obtain ⟨c,hc,miss⟩ := adm q hq
    obtain ⟨j,_,hit⟩ := prime_grid_hit (b+c) M q 0 hq divides (by have := hq.1; omega)
    have d : q∣(b+j*M)+c := Nat.dvd_of_mod_eq_zero (by
      rw [show b+j*M+c=(b+c)+j*M by omega]; exact hit)
    exact ⟨j,fun s hs bad => miss s hs ((cancel _ _ _ _ bad d).trans (Nat.mod_eq_of_lt hc))⟩

open ShallowWheel in
def offsets (D : Nat) : List Nat :=
  if D=2 then [0,10,16,22,28,30,36,42,52,58,60,66,72,78,88]
  else if D=4 then [0,10,12,22,24,34,36,46] else [0,6,12,18]

def Window (W D L : Nat) (p g : Nat → Nat) : Prop :=
  (∀ j, j≤L+1 → Nat.Coprime (p j) W) ∧
  (∀ j, j≤L → 1≤g j ∧ g j≤5 ∧ p (j+1)=p j+2*g j) ∧
  (∀ j, j<L → absDiff (g j) (g (j+1))=0 ∨ absDiff (g j) (g (j+1))=D)

open ShallowWheel in
/-- At all three cutoffs, a single admissible positive tuple admits an infinite
progression of wheel witnesses with every intermediate offset composite.
The positive tuple on this progression is still locally admissible. -/
theorem extremal_constellations (D W lower : Nat) (hw : 0<W) :
    Admissible (offsets D) ∧ ∃ b M, lower<b ∧ 0<M ∧ W∣M ∧
      (∀ n, Window W D (cutoff D) (fun j => b+n*M+(offsets D)[j]!)
        (fun j => (witnessGaps D)[j]!)) ∧
      (∀ n z, z≤(offsets D)[cutoff D+1]! → z∉offsets D → ¬IsPrime (b+n*M+z)) ∧
      ∀ q, IsPrime q → ∃ n, ∀ s, s∈offsets D → ¬q∣(b+n*M+s) := by
  classical
  let c := if D=2 then 2 else if D=4 then 4 else 0
  have vals : c=0 ∨ c=2 ∨ c=4 := by
    by_cases d : D=2 <;> by_cases e : D=4 <;> simp [c,d,e]
  have same : offsets D=offsets c ∧ cutoff D=cutoff c ∧ witnessGaps D=witnessGaps c ∧
      (c=0 ∨ c=D) := by
    by_cases d : D=2 <;> by_cases e : D=4 <;> simp [c,d,e,offsets,cutoff,witnessGaps]
  obtain ⟨sites,lens,gaps,ampl⟩ := same
  have cert (v : Nat) (hv : v=0 ∨ v=2 ∨ v=4) :
      (∀ q : Fin 16, IsPrime q.val → ∃ r : Fin q.val, ∀ s∈offsets v, s%q.val ≠ r.val) ∧
      (offsets v).length ≤ 15 ∧ (∀ s∈offsets v, s≤88) ∧
      (∀ j : Fin (cutoff v+2), (offsets v)[j.val]! ∈ offsets v) ∧
      (∀ j : Fin (cutoff v+1), 1≤(witnessGaps v)[j.val]! ∧ (witnessGaps v)[j.val]!≤5 ∧
        (offsets v)[j.val+1]! = (offsets v)[j.val]! + 2*(witnessGaps v)[j.val]!) ∧
      ∀ j : Fin (cutoff v), absDiff (witnessGaps v)[j.val]! (witnessGaps v)[j.val+1]! =0 ∨
        absDiff (witnessGaps v)[j.val]! (witnessGaps v)[j.val+1]! =v := by
    rcases hv with rfl|rfl|rfl <;> decide
  obtain ⟨small,len,width,mem,step,diff⟩ := cert c vals
  have adm : Admissible (offsets c) := by
    intro q hp
    by_cases lt : q<16
    · obtain ⟨r,hr⟩ := small ⟨q,lt⟩ hp
      exact ⟨r.val,r.isLt,hr⟩
    apply Classical.byContradiction
    intro no
    let xs := (offsets c).map (fun s => s%q)
    have incl : List.range q ⊆ xs := by
      intro r h
      have hit : ∃ s, s∈offsets c ∧ s%q=r := by
        apply Classical.byContradiction
        intro miss
        exact no ⟨r,List.mem_range.mp h,fun s hs eq => miss ⟨s,hs,eq⟩⟩
      obtain ⟨s,hs,eq⟩ := hit
      exact List.mem_map.mpr ⟨s,hs,eq⟩
    have ub := List.Nodup.length_le_of_subset List.nodup_range incl
    simp [xs] at ub; omega
  obtain ⟨b,M,start,pos,dvd,units,blocked,possible⟩ :=
    exact_pattern_progression (offsets c) 88 W lower hw width adm
  rw [sites,lens,gaps]
  refine ⟨adm,b,M,start,pos,dvd,?_,fun n z hz => blocked n z (Nat.le_trans hz ?_),possible⟩
  · intro n
    refine ⟨fun j hj => ?_,fun j hj => ?_,fun j hj => ?_⟩
    · have cop := units n _ (mem ⟨j,by omega⟩)
      have d := Nat.gcd_dvd_gcd_of_dvd_right (b+n*M+(offsets c)[j]!) dvd
      rw [cop.gcd_eq_one] at d
      exact Nat.eq_one_of_dvd_one d
    · obtain ⟨lo,hi,eq⟩ := step ⟨j,by omega⟩
      exact ⟨lo,hi,by change b+n*M+(offsets c)[j+1]! = (b+n*M+(offsets c)[j]!) + 2*(witnessGaps c)[j]!; rw [eq]; simp only [Nat.add_assoc]⟩
    · rcases diff ⟨j,hj⟩ with eq|eq
      · exact Or.inl eq
      · rcases ampl with e|e
        · exact Or.inl (eq.trans e)
        · exact Or.inr (eq.trans e)
  · exact width _ (mem ⟨cutoff c+1,by omega⟩)

open ShallowWheel in
/-- The sharp mod-210 classification survives every extension of the wheel. -/
theorem exact_wheel_cutoff (W D L : Nat) (hw : 0<W) (div : 210∣W) (hD : D≠1) :
    (∃ p g, Window W D L p g) ↔ L≤cutoff D := by
  constructor
  · rintro ⟨p,g,u,step,edges⟩
    apply window_bound hD (p:=p) (g:=g)
    refine ⟨fun j hj => ?_,step,edges⟩
    have small := Nat.gcd_dvd_gcd_of_dvd_right (p j) div
    rw [(u j hj).gcd_eq_one] at small
    rw [←Nat.gcd_rec,Nat.gcd_comm]
    exact Nat.eq_one_of_dvd_one small
  · intro hl
    obtain ⟨_,b,M,_,_,_,legal,_,_⟩ := extremal_constellations D W 0 hw
    obtain ⟨units,step,edges⟩ := legal 0
    exact ⟨_,_,fun j hj => units j (by omega),fun j hj => step j (by omega),
      fun j hj => edges j (by omega)⟩

/-- Concrete starts for which the selected sites are exactly the consecutive
units in the entire interval. The wheel is 19#, 17#, or 11# respectively. -/
theorem consecutive_wheel_units (D : Nat) :
    let W := if D=2 then 9699690 else if D=4 then 510510 else 2310
    let b := if D=2 then 7124671 else if D=4 then 60667 else 251
    ∀ j, j≤(offsets D)[ShallowWheel.cutoff D+1]! →
      (Nat.Coprime (b+j) W ↔ j∈offsets D) := by
  have finite (v : Nat) (hv : v=0 ∨ v=2 ∨ v=4) :
      let W := if v=2 then 9699690 else if v=4 then 510510 else 2310
      let b := if v=2 then 7124671 else if v=4 then 60667 else 251
      ∀ j : Fin ((offsets v)[ShallowWheel.cutoff v+1]!+1),
        Nat.Coprime (b+j.val) W ↔ j.val∈offsets v := by
    rcases hv with rfl|rfl|rfl <;> decide
  by_cases two : D=2
  · subst D; exact fun j hj => finite 2 (by simp) ⟨j,by omega⟩
  by_cases four : D=4
  · subst D; exact fun j hj => finite 4 (by simp) ⟨j,by omega⟩
  dsimp only
  intro j hj
  have eq : offsets D=offsets 0 ∧ ShallowWheel.cutoff D=ShallowWheel.cutoff 0 := by
    simp [offsets,ShallowWheel.cutoff,two,four]
  rw [eq.1,eq.2] at hj
  simpa [two,four,eq.1] using finite 0 (by simp) ⟨j,by omega⟩

end Conjecture.SharpConstellations
