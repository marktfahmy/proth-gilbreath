import Conjecture.RecordLoss
import Conjecture.SourceResidueLoss

namespace Conjecture.TwoUnitPath

open GreedyFootprint RecordLoss

/-- The actual amplitude on the canonical greedy path at a given cut. -/
def pathValue (S r : Nat) : Nat := h r (pathColumn h1 S r)

private theorem pathValue_zero (S : Nat) :
    pathValue S 0=h1 (leaf h1 S 0) := by
  simp [pathValue,pathColumn,h,d]

private theorem pathValue_tip (S : Nat) : pathValue S S=h S 0 := by
  simp [pathValue,pathColumn,leaf]

theorem pathValue_noninc (S r t : Nat) (rt : r≤t) (ts : t≤S) :
    pathValue S t≤pathValue S r := by
  have eq := path_restart h1 S r t rt ts
  have restart := d_restart h1 r (t-r) (pathColumn h1 S t)
  rw [show r+(t-r)=t by omega] at restart
  have bound := (leaf_bounds (d h1 r) (t-r) (pathColumn h1 S t)).2.2
  rw [←restart,←eq] at bound
  exact bound

private theorem path_raw_source (S r : Nat) (fit : r≤S) :
    h1 (leaf h1 r (pathColumn h1 S r))=h1 (leaf h1 S 0) := by
  have eq := path_restart h1 S 0 r (Nat.zero_le _) fit
  simp only [pathColumn,Nat.sub_zero,d] at eq
  exact congrArg h1 eq.symm

private theorem first_step_loss (S : Nat) (fit : 1≤S) :
    pathValue S 1+1≤h1 (leaf h1 S 0) := by
  let i := pathColumn h1 S 1
  have source := path_raw_source S 1 fit
  change h1 (if h1 (i+1)≤h1 i then i else i+1)=h1 (leaf h1 S 0) at source
  change absDiff (h1 i) (h1 (i+1))+1≤h1 (leaf h1 S 0)
  have l := SourceEscape.half_gap_pos i
  have r := SourceEscape.half_gap_pos (i+1)
  unfold absDiff
  split at source <;> omega

private theorem row_two_unit : h 2 0=1 := by
  obtain ⟨x,y,z⟩ := first_half_gaps
  change absDiff (absDiff (h1 0) (h1 1)) (absDiff (h1 1) (h1 2))=1
  rw [x,y,z]
  decide

/-- If a path reaches its final amplitude already at a cut, the entire
base interval at that cut is divisible by the apex. -/
theorem saturated_tail_grid (S r : Nat) (fit : r≤S)
    (equal : pathValue S r=h S 0) :
    ∀ j≤S-r, h S 0∣h r j := by
  have tip : d (d h1 r) (S-r) 0=h S 0 := by
    rw [←d_restart,show r+(S-r)=S by omega]; rfl
  have eq : (d h1 r) (leaf (d h1 r) (S-r) 0)=d (d h1 r) (S-r) 0 := by
    rw [tip]
    exact equal
  intro j hj
  have div := lossless_divides (d h1 r) (S-r) 0 eq j (Nat.zero_le _) (by omega)
  rw [tip] at div
  exact div

private theorem dvd_absDiff_mod_eq (q x y : Nat) (hd : q∣absDiff x y) : x%q=y%q := by
  unfold absDiff at hd
  by_cases le : x≤y
  · rw [Nat.sub_eq_zero_of_le le,Nat.zero_add] at hd
    obtain ⟨k,eq⟩ := hd
    have same : y=x+q*k := by omega
    simp [same]
  · have ge : y≤x := by omega
    rw [Nat.sub_eq_zero_of_le ge,Nat.add_zero] at hd
    obtain ⟨k,eq⟩ := hd
    have same : x=y+q*k := by omega
    simp [same]

/-- When the last loss is one, the whole preceding row interval is in
the affine residue class one modulo the final surviving amplitude. -/
theorem final_unit_loss_affine (S a : Nat) (fit : a≤S) (ap : 1≤a)
    (bad : 2≤h S 0) (equal : pathValue S a=h S 0)
    (prior : pathValue S (a-1)=h S 0+1) :
    ∀ j≤S-a+1, h (a-1) j%h S 0=1 := by
  let v := h S 0
  have grid := saturated_tail_grid S a fit equal
  have constant (j : Nat) (hj : j≤S-a+1) :
      h (a-1) j%v=h (a-1) 0%v := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have div : v∣h ((a-1)+1) j := by
        rw [show a-1+1=a by omega]
        exact grid j (by omega)
      change v∣absDiff (h (a-1) j) (h (a-1) (j+1)) at div
      exact (dvd_absDiff_mod_eq v _ _ div).symm.trans (ih (by omega))
  let i := pathColumn h1 S (a-1)
  have inside : i≤S-a+1 := by
    have hfit := pathColumn_fit h1 S (a-1)
    change i≤S-(a-1) at hfit
    omega
  have hit : h (a-1) i=v+1 := prior
  have base := constant i inside
  rw [hit,Nat.add_mod_left] at base
  have one : 1%v=1 := Nat.mod_eq_of_lt (by omega)
  rw [one] at base
  intro j hj
  exact (constant j hj).trans base.symm

/-- Exact finite structure of a canonical nonbinary half-apex which loses
at most two units from its actual greedy raw source. The first unit loss
occurs at the raw row, the second at the first cut `a` of final amplitude;
the intervening cone and the final cone have different divisibility grids. -/
theorem canonical_two_unit_path (S : Nat) (hs : 2≤S) (bad : 2≤h S 0)
    (budget : h1 (leaf h1 S 0)≤h S 0+2) :
    let G := h1 (leaf h1 S 0)
    let v := h S 0
    G=v+2 ∧ 3∣G ∧ ∃ a i, 3≤a ∧ a≤S ∧
      i=pathColumn h1 S (a-1) ∧ i+(a-1)≤S ∧
      pathValue S a=v ∧ h (a-1) i=G-1 ∧
      h1 (leaf h1 (a-1) i)=G ∧
      (∃ k≤a-1, h1 (i+k)=1) ∧
      (∀ k≤a-2, G-1∣h 1 (i+k)) ∧
      (∀ t, a≤t → t≤S → v∣h t 0) ∧
      (∀ j≤S-a+1, h (a-1) j%v=1) := by
  let G := h1 (leaf h1 S 0)
  let v := h S 0
  change G≤v+2 at budget
  change 2≤v at bad
  have lower (r : Nat) (fit : r≤S) : v≤pathValue S r := by
    have h := pathValue_noninc S r S fit (Nat.le_refl S)
    simpa only [pathValue_tip] using h
  have two : v+1≤pathValue S 2 := by
    have lo := lower 2 hs
    by_cases eq : pathValue S 2=v
    · have div := saturated_tail_grid S 2 hs eq 0 (by omega)
      rw [row_two_unit] at div
      have := Nat.eq_one_of_dvd_one div
      omega
    · omega
  have first := first_step_loss S (by omega)
  change pathValue S 1+1≤G at first
  have mono := pathValue_noninc S 1 2 (by decide) hs
  have exactBudget : G=v+2 := by omega
  have atOne : pathValue S 1=v+1 := by omega
  have atTwo : pathValue S 2=v+1 := by omega
  have modulo : 3∣G := by
    apply Classical.byContradiction
    intro no
    let i2 := pathColumn h1 S 2
    have source : SourceResidueLoss.sourceTwo i2=G := path_raw_source S 2 hs
    have large : 4≤SourceResidueLoss.sourceTwo i2 := by rw [source,exactBudget]; omega
    have nonzero : SourceResidueLoss.sourceTwo i2%3≠0 := by
      rw [source]
      exact fun z => no (Nat.dvd_of_mod_eq_zero z)
    have cap := SourceResidueLoss.row_two_source_loss_two i2 large nonzero
    rw [source] at cap
    change pathValue S 2+2≤G at cap
    omega
  obtain ⟨a,⟨ha,equal⟩,least⟩ := least_nat_witness
    (P := fun r => r≤S ∧ pathValue S r=v) ⟨S,Nat.le_refl _,pathValue_tip S⟩
  have a3 : 3≤a := by
    apply Classical.byContradiction
    intro small
    have h := pathValue_noninc S a 2 (by omega) hs
    rw [equal,atTwo] at h
    omega
  let i := pathColumn h1 S (a-1)
  have before : pathValue S (a-1)=v+1 := by
    have lo := lower (a-1) (by omega)
    have hi := pathValue_noninc S 1 (a-1) (by omega) (by omega)
    rw [atOne] at hi
    have ne : pathValue S (a-1)≠v := by
      intro hit
      have h := least (a-1) ⟨by omega,hit⟩
      omega
    omega
  have src : h1 (leaf h1 (a-1) i)=G := path_raw_source S (a-1) (by omega)
  have tip : h (a-1) i=G-1 := by change pathValue S (a-1)=G-1; omega
  have unitGrid := unit_loss_forces_grid h1 (a-2) i G SourceEscape.half_gap_pos
    (by omega) (by rw [show 1+(a-2)=a-1 by omega,src]; exact Nat.le_refl _)
    (by rw [show 1+(a-2)=a-1 by omega]; change G-1≤h (a-1) i; omega)
  have fit := pathColumn_fit h1 S (a-1)
  change i≤S-(a-1) at fit
  refine ⟨exactBudget,modulo,a,i,a3,ha,rfl,by omega,equal,tip,src,?_,unitGrid.2,?_,?_⟩
  · simpa only [show a-2+1=a-1 by omega] using unitGrid.1
  · intro t hat ht
    have top := lower t ht
    have mid := pathValue_noninc S a t hat ht
    rw [equal] at mid
    have eqt : pathValue S t=v := by omega
    exact saturated_tail_grid S t ht eqt 0 (by omega)
  · exact final_unit_loss_affine S a ha (by omega) bad equal before

/-- An odd prime factor of the first surviving amplitude bounds the height
of its unit-loss cone. No lower bound on the prime at the start of the
original cone is needed: discarding the first q gaps removes the exception. -/
theorem unit_grid_odd_factor_bound (a i G q : Nat) (ha : 3≤a)
    (prime : IsPrime q) (odd : 2<q) (factor : q∣G-1)
    (unitGap : ∃ k≤a-1, h1 (i+k)=1)
    (grid : ∀ k≤a-2, G-1∣h 1 (i+k)) : a+2≤2*q := by
  have same (k : Nat) (hk : k≤a-1) : h1 (i+k)%q=h1 i%q := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hd := Nat.dvd_trans factor (grid k (by omega))
      change q∣absDiff (h1 (i+k)) (h1 (i+k+1)) at hd
      rw [show i+(k+1)=i+k+1 by omega]
      exact (dvd_absDiff_mod_eq q _ _ hd).symm.trans (ih (by omega))
  obtain ⟨k,hk,one⟩ := unitGap
  have initial := same k hk
  rw [one,Nat.mod_eq_of_lt (by omega : 1<q)] at initial
  by_cases short : a≤q+1
  · omega
  · let L := a-1-q
    have residue : h1 (i+q)%q=1 := (same q (by omega)).trans initial.symm
    have unit : ¬ q∣2*h1 (i+q) := by
      intro hd
      have zero := Nat.mod_eq_zero_of_dvd hd
      rw [Nat.mul_mod,Nat.mod_eq_of_lt odd,residue,Nat.mul_one,
        Nat.mod_eq_of_lt odd] at zero
      omega
    have past : q<nthPrime (i+q+1) := by
      have bound := nthPrime_lower (i+q+1)
      omega
    have tail (j : Nat) (hj : j<L) : q∣h 1 (i+q+j) := by
      rw [show i+q+j=i+(q+j) by omega]
      exact Nat.dvd_trans factor (grid (q+j) (by dsimp [L] at hj; omega))
    have bound := ShallowPrimes.prime_grid_length (i+q) L q prime past unit tail
    dsimp [L] at bound
    omega

end Conjecture.TwoUnitPath
