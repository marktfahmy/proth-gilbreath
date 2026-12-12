import Conjecture.SharpConstellations
import Conjecture.Bridge

namespace Conjecture.SeparatingWheels

open SharpConstellations

/-- The primorial using all primes at most p. -/
def wheelThrough (p : Nat) : Nat := (primesBelow (p+1)).reverse.prod

/-- The three extremal tuples first occur as consecutive wheel units at these primes. -/
def separatingPrime (D : Nat) : Nat := if D=2 then 19 else if D=4 then 17 else 11

/-- The units in the whole translated closed interval are exactly the required sites. -/
def Separates (D W b : Nat) : Prop :=
  ∀ j, j≤(offsets D)[ShallowWheel.cutoff D+1]! → (Nat.Coprime (b+j) W ↔ j∈offsets D)

theorem reduce_unit (a j W : Nat) :
    Nat.Coprime (a%W+j) W ↔ Nat.Coprime (a+j) W := by
  unfold Nat.Coprime
  rw [Nat.gcd_comm (a%W+j), Nat.gcd_rec W (a%W+j), Nat.mod_add_mod,
      ← Nat.gcd_rec, Nat.gcd_comm]

/-- Lift surviving residues one modulus at a time. The factors are processed
from right to left, so the smallest primes eliminate candidates first. -/
def roots (H : List Nat) : List Nat → List Nat
  | [] => [0]
  | p::ps =>
    ((roots H ps).flatMap fun r => (List.range p).map (fun k => r+ps.prod*k)).filter
      (fun r => H.all (fun j => decide (Nat.Coprime (r+j) p)))

theorem roots_cover (H ps : List Nat) (a : Nat) (lt : a < ps.prod)
    (units : ∀ j∈H, Nat.Coprime (a+j) ps.prod) : a∈roots H ps := by
  induction ps generalizing a with
  | nil =>
    have : a=0 := by simpa using lt
    simp [roots,this]
  | cons p ps ih =>
    rw [List.prod_cons] at lt units
    have pos : 0<ps.prod := by
      apply Classical.byContradiction
      intro h
      simp [show ps.prod=0 by omega] at lt
    have start := ih (a%ps.prod) (Nat.mod_lt _ pos)
      (fun j hj => (reduce_unit _ _ _).2
        (Nat.Coprime.coprime_dvd_right (Nat.dvd_mul_left _ _) (units j hj)))
    apply List.mem_filter.mpr
    constructor
    · apply List.mem_flatMap.mpr
      refine ⟨a%ps.prod,start,List.mem_map.mpr ⟨a/ps.prod,?_,Nat.mod_add_div _ _⟩⟩
      exact List.mem_range.mpr ((Nat.div_lt_iff_lt_mul pos).2 lt)
    · exact List.all_eq_true.mpr (fun j hj =>
        decide_eq_true (Nat.Coprime.coprime_dvd_right (Nat.dvd_mul_right _ _) (units j hj)))

private def leaks (D n : Nat) : Bool :=
  (roots (offsets D) (primesBelow (n+1)).reverse).all fun b =>
    (List.range ((offsets D)[ShallowWheel.cutoff D+1]!+1)).any (fun j =>
      decide (j∉offsets D ∧ Nat.Coprime (b+j) (wheelThrough n)))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
/-- The stated primorial attains each representative tuple as an exact run of units.
Every smaller primorial leaves an extra unit whenever it retains all required sites. -/
theorem least_separating_primorial (D : Nat) :
    (∃ b, Separates D (wheelThrough (separatingPrime D)) b) ∧
    ∀ p, p<separatingPrime D → ∀ b, ¬Separates D (wheelThrough p) b := by
  have cert (v : Nat) (hv : v=0 ∨ v=2 ∨ v=4) :
      wheelThrough (separatingPrime v) = (if v=2 then 9699690 else if v=4 then 510510 else 2310) ∧
      (∀ j∈offsets v, j≤(offsets v)[ShallowWheel.cutoff v+1]!) ∧
      ∀ p : Fin (separatingPrime v), 0<wheelThrough p ∧ leaks v p=true := by
    rcases hv with rfl|rfl|rfl <;> decide
  let v := if D=2 then 2 else if D=4 then 4 else 0
  have h : (v=0 ∨ v=2 ∨ v=4) ∧ offsets D=offsets v ∧
      ShallowWheel.cutoff D=ShallowWheel.cutoff v ∧ separatingPrime D=separatingPrime v := by
    by_cases d : D=2 <;> by_cases e : D=4 <;> simp [v,d,e,offsets,ShallowWheel.cutoff,separatingPrime]
  obtain ⟨wheel,width,all⟩ := cert v h.1
  unfold Separates
  rw [h.2.1,h.2.2.1,h.2.2.2]
  constructor
  · exact ⟨_,wheel.symm ▸ consecutive_wheel_units v⟩
  · intro p hp b sep
    obtain ⟨pos,leak⟩ := all ⟨p,hp⟩
    have units (j : Nat) (hj : j∈offsets v) : Nat.Coprime (b+j) (wheelThrough p) :=
      (sep j (width j hj)).2 hj
    have rt := roots_cover (offsets v) (primesBelow (p+1)).reverse (b % wheelThrough p)
      (Nat.mod_lt _ pos) (fun j hj => (reduce_unit b j _).2 (units j hj))
    have yes := List.all_eq_true.mp leak _ rt
    obtain ⟨j,hj,ev⟩ := List.any_eq_true.mp yes
    obtain ⟨outside,good⟩ := of_decide_eq_true ev
    exact outside ((sep j (by have := List.mem_range.mp hj; omega)).1 ((reduce_unit _ _ _).1 good))


/-- Complete sets of starts modulo the first separating primorial. -/
def firstResidues (D : Nat) : List Nat :=
  if D=2 then [7124671] else if D=4 then [60667,449797] else [251,971,1321,2041]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
theorem minimal_wheel_residues (D b : Nat) :
    let W := wheelThrough (separatingPrime D)
    Separates D W b ↔ b%W∈firstResidues D := by
  let v := if D=2 then 2 else if D=4 then 4 else 0
  have types : (v=0 ∨ v=2 ∨ v=4) ∧ offsets D=offsets v ∧
      ShallowWheel.cutoff D=ShallowWheel.cutoff v ∧ separatingPrime D=separatingPrime v ∧
      firstResidues D=firstResidues v := by
    by_cases t : D=2 <;> by_cases f : D=4 <;>
      simp [v,t,f,offsets,ShallowWheel.cutoff,separatingPrime,firstResidues]
  have cert (c : Nat) (hc : c=0 ∨ c=2 ∨ c=4) :
      let bound := (offsets c)[ShallowWheel.cutoff c+1]!
      let ps := (primesBelow (separatingPrime c+1)).reverse
      let W := ps.prod
      0<W ∧ (∀ j∈offsets c, j≤bound) ∧
      (∀ r∈roots (offsets c) ps, r∈firstResidues c ∨
        ∃ j : Fin (bound+1), j.val∉offsets c ∧ Nat.Coprime (r+j.val) W) ∧
      ∀ r∈firstResidues c, ∀ j : Fin (bound+1), Nat.Coprime (r+j.val) W ↔ j.val∈offsets c := by
    rcases hc with rfl|rfl|rfl <;> decide
  obtain ⟨pos,width,reject,accept⟩ := cert v types.1
  let W := wheelThrough (separatingPrime v)
  dsimp only
  unfold Separates
  rw [types.2.1,types.2.2.1,types.2.2.2.1,types.2.2.2.2]
  constructor
  · intro exactSites
    have rt := roots_cover (offsets v) (primesBelow (separatingPrime v+1)).reverse (b%W)
      (Nat.mod_lt _ pos) (fun j hj => (reduce_unit b j W).2 ((exactSites j (width j hj)).2 hj))
    rcases reject _ rt with good|⟨j,hole,unit⟩
    · exact good
    · exact False.elim (hole ((exactSites j.val (by omega)).1 ((reduce_unit b j W).1 unit)))
  · intro good j hj
    exact (reduce_unit b j W).symm.trans (accept _ good ⟨j,by omega⟩)

end Conjecture.SeparatingWheels
