import Conjecture.PhaseRecurrence

namespace Conjecture.RootContent

/-- Divisibility of a pair's left member and its absolute difference
implies divisibility of its right member. -/
private theorem dvd_of_left_diff (q x y : Nat) (hx : q∣x)
    (hd : q∣absDiff x y) : q∣y := by
  by_cases le : x≤y
  · simp only [absDiff,Nat.sub_eq_zero_of_le le,Nat.zero_add] at hd
    exact Nat.sub_add_cancel le ▸ Nat.dvd_add hd hx
  · have ge : y≤x := Nat.le_of_not_ge le
    simp only [absDiff,Nat.sub_eq_zero_of_le ge,Nat.add_zero] at hd
    exact (Nat.dvd_sub_iff_right ge hx).mp hd

/-- A common divisor of a temporal boundary tail divides the complete
horizontal row at the starting depth, and every later row. -/
theorem temporal_dvd_horizontal (a : Nat → Nat) (q T : Nat)
    (tail : ∀ t, T≤t → q∣d a t 0) :
    ∀ i t, T≤t → q∣d a t i := by
  intro i
  induction i with
  | zero => exact tail
  | succ i ih =>
    intro t ht
    have par := ih (t+1) (by omega)
    change q∣absDiff (d a t i) (d a t (i+1)) at par
    exact dvd_of_left_diff q _ _ (ih t ht) par

/-- The full canonical left entry at temporal index `t`. -/
def fullRoot (t : Nat) : Nat := d nthPrime (t+1) 0

theorem fullRoot_pos (t : Nat) : 0<fullRoot t := by
  have odd : fullRoot t % 2=1 := prime_left_odd (by omega)
  omega

/-- No odd prime or composite greater than one divides all full roots
on any temporal tail, provided the displayed prime-string exit hypothesis. -/
theorem prime_tail_no_common_divisor (exits : PhaseRecurrence.ClassExits)
    (T q : Nat) (big : 2≤q) : ¬ (∀ t, T≤t → q∣fullRoot t) := by
  intro common
  have oddq : q%2=1 := by
    obtain ⟨k,hk⟩ := common T (by omega)
    have odd : fullRoot T % 2=1 := prime_left_odd (by omega)
    by_cases he : q%2=0
    · rw [hk,Nat.mul_mod,he,Nat.zero_mul] at odd
      omega
    · omega
  have cop : Nat.Coprime q 2 := by
    change q.gcd 2=1
    have pos := Nat.gcd_pos_of_pos_right q (by decide : 0<2)
    have small := Nat.le_of_dvd (by decide : 0<2) (Nat.gcd_dvd_right q 2)
    by_cases two : q.gcd 2=2
    · have div := Nat.gcd_dvd_left q 2
      rw [two] at div
      have even := Nat.mod_eq_zero_of_dvd div
      omega
    · omega
  have tail : ∀ t, T+1≤t → q∣d nthPrime t 0 := by
    intro t ht
    have hit := common (t-1) (by omega)
    simpa [fullRoot,show t-1+1=t by omega] using hit
  have row := temporal_dvd_horizontal nthPrime q (T+1) tail
  have half : ∀ i, q∣h T i := by
    intro i
    have div := row (i+1) (T+1) (by omega)
    rw [prime_tail_half T i] at div
    exact cop.dvd_of_dvd_mul_left div
  obtain ⟨m,w,seed,exitColor⟩ := exits q T big
  obtain ⟨j,_,miss⟩ := PrimeLandmarks.residue_change_forces_cell q T m w seed exitColor
  exact miss (half (m+j))

/-- Inclusive gcd of the entries `b T, ..., b (T+n)`. -/
def intervalGcd (b : Nat → Nat) (T : Nat) : Nat → Nat
  | 0 => b T
  | n+1 => Nat.gcd (intervalGcd b T n) (b (T+n+1))

theorem dvd_intervalGcd_iff (b : Nat → Nat) (q T n : Nat) :
    q∣intervalGcd b T n ↔ ∀ j≤n, q∣b (T+j) := by
  induction n with
  | zero => simp [intervalGcd]
  | succ n ih =>
    constructor
    · intro hd j hj
      by_cases last : j=n+1
      · subst j
        exact Nat.dvd_trans hd (Nat.gcd_dvd_right _ _)
      · exact ih.mp (Nat.dvd_trans hd (Nat.gcd_dvd_left _ _)) j (by omega)
    · intro all
      exact Nat.dvd_gcd (ih.mpr (fun j hj => all j (by omega))) (all (n+1) (by omega))

private theorem intervalGcd_dvd_mono (b : Nat → Nat) (T n k : Nat) (fit : n≤k) :
    intervalGcd b T k∣intervalGcd b T n := by
  apply (dvd_intervalGcd_iff b _ T n).mpr
  intro j hj
  exact (dvd_intervalGcd_iff b _ T k).mp (Nat.dvd_refl _) j (by omega)

/-- A positive-start temporal sequence with no common divisor greater
than one on its given tail has a finite initial interval of gcd one.
This is the finite extraction by the descending sequence of gcds. -/
theorem finite_gcd_of_tail_content (b : Nat → Nat) (T : Nat) (pos : 0<b T)
    (noCommon : ∀ q, 2≤q → ¬ (∀ t, T≤t → q∣b t)) :
    ∃ E, T≤E ∧ intervalGcd b T (E-T)=1 := by
  obtain ⟨g,⟨n,hg⟩,least⟩ := least_nat_witness
    (P := fun q => ∃ n, intervalGcd b T n=q) ⟨b T,0,rfl⟩
  have dstart := (dvd_intervalGcd_iff b (intervalGcd b T n) T n).mp (Nat.dvd_refl _) 0 (by omega)
  rw [hg,Nat.add_zero] at dstart
  have positive : 0<g := by
    obtain ⟨k,e⟩ := dstart
    by_cases zero : g=0
    · simp [zero] at e
      omega
    · omega
  have common (t : Nat) (ht : T≤t) : g∣b t := by
    let k := max n (t-T)
    have d := intervalGcd_dvd_mono b T n k (Nat.le_max_left ..)
    rw [hg] at d
    have hi := Nat.le_of_dvd positive d
    have lo := least (intervalGcd b T k) ⟨k,rfl⟩
    have eq : intervalGcd b T k=g := by omega
    have hit := (dvd_intervalGcd_iff b _ T k).mp (Nat.dvd_refl _) (t-T) (Nat.le_max_right ..)
    simpa only [eq,Nat.add_sub_cancel' ht] using hit
  have unit : g=1 := by
    by_cases big : 2≤g
    · exact False.elim (noCommon g big common)
    · omega
  exact ⟨T+n,by omega,by rwa [show T+n-T=n by omega,hg]⟩

/-- The actual gcd of the full roots in the inclusive interval `[T,E]`. -/
def rootIntervalGcd (T E : Nat) : Nat := intervalGcd fullRoot T (E-T)

theorem dvd_rootIntervalGcd_iff (q T E : Nat) (fit : T≤E) :
    q∣rootIntervalGcd T E ↔ ∀ t, T≤t → t≤E → q∣fullRoot t := by
  unfold rootIntervalGcd
  rw [dvd_intervalGcd_iff]
  constructor
  · intro all t ht he
    simpa only [Nat.add_sub_cancel' ht] using all (t-T) (by omega)
  · intro all j hj
    exact all (T+j) (by omega) (by omega)

/-- Every late full-root tail contains a finite interval with gcd one.
The only prime-string input is `ClassExits`. This is a content theorem,
not the assertion that any individual root in the interval equals one. -/
theorem prime_finite_root_content (exits : PhaseRecurrence.ClassExits) (T : Nat) :
    ∃ E, T≤E ∧ rootIntervalGcd T E=1 :=
  finite_gcd_of_tail_content fullRoot T (fullRoot_pos T)
    (prime_tail_no_common_divisor exits T)

theorem prime_finite_root_common_divisors (exits : PhaseRecurrence.ClassExits) (T : Nat) :
    ∃ E, T≤E ∧ ∀ q, (∀ t, T≤t → t≤E → q∣d nthPrime (t+1) 0) → q=1 := by
  obtain ⟨E,fit,one⟩ := prime_finite_root_content exits T
  refine ⟨E,fit,fun q all => ?_⟩
  have hd := (dvd_rootIntervalGcd_iff q T E fit).mpr all
  rw [one] at hd
  exact Nat.eq_one_of_dvd_one hd

/-- A unit-free full-root tail must have arbitrarily late strict rises.
Each such rise uses a half-root of at least four. Otherwise the full
roots would eventually be nonincreasing and stabilize at their positive
minimum, contradicting the prime-string exclusion of a common divisor. -/
theorem prime_unit_free_strict_rise (exits : PhaseRecurrence.ClassExits)
    (T : Nat) (avoid : ∀ t, T≤t → fullRoot t≠1) :
    ∀ L, ∃ t, max T L≤t ∧ fullRoot t<h t 0 ∧ 4≤h t 0 := by
  intro L
  apply Classical.byContradiction
  intro absent
  have down (t : Nat) (ht : max T L≤t) : fullRoot (t+1)≤fullRoot t := by
    by_cases le : h t 0≤fullRoot t
    · have step := prime_left_step t
      change fullRoot (t+1)=absDiff (fullRoot t) (2*h t 0) at step
      unfold absDiff at step
      omega
    · have odd : fullRoot t%2=1 := prime_left_odd (by omega)
      have ne := avoid t (by omega)
      exact False.elim (absent ⟨t,ht,by omega,by omega⟩)
  obtain ⟨q,⟨s,hs,hq⟩,least⟩ := least_nat_witness
    (P := fun q => ∃ t, max T L≤t ∧ fullRoot t=q)
    ⟨fullRoot (max T L),max T L,Nat.le_refl _,rfl⟩
  have big : 2≤q := by
    have odd : fullRoot s%2=1 := prime_left_odd (by omega)
    have ne := avoid s (by omega)
    omega
  have constant (j : Nat) : fullRoot (s+j)=q := by
    induction j with
    | zero => simpa only [Nat.add_zero] using hq
    | succ j ih =>
      have upper := down (s+j) (by omega)
      rw [ih] at upper
      have lower := least (fullRoot (s+j+1)) ⟨s+j+1,by omega,rfl⟩
      rw [show s+(j+1)=s+j+1 by omega]
      omega
  apply prime_tail_no_common_divisor exits s q big
  intro t ht
  have value := constant (t-s)
  rw [Nat.add_sub_cancel' ht] at value
  rw [value]
  exact Nat.dvd_refl _

/-- If all sufficiently late canonical half-roots are at most three,
there is an actual unit full-root arbitrarily far out on that tail. -/
theorem prime_units_of_half_cap_three (exits : PhaseRecurrence.ClassExits)
    (T : Nat) (cap : ∀ t, T≤t → h t 0≤3) :
    ∀ L, ∃ t, max T L≤t ∧ fullRoot t=1 := by
  intro L
  apply Classical.byContradiction
  intro absent
  have avoid (t : Nat) (ht : max T L≤t) : fullRoot t≠1 :=
    fun eq => absent ⟨t,ht,eq⟩
  obtain ⟨t,ht,_,big⟩ := prime_unit_free_strict_rise exits (max T L) avoid (max T L)
  have small := cap t (by omega)
  omega

end Conjecture.RootContent
