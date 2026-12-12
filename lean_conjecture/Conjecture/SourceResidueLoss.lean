import Conjecture.SourceEscape

namespace Conjecture.SourceResidueLoss

open GreedyFootprint

/-- Past the prime three, two consecutive half-gaps cannot have the same
nonzero residue modulo three: the three prime positions would cover all
residue classes. The gaps need not have equal magnitudes. -/
theorem adjacent_residue_obstruction (i : Nat) (past : 1≤i)
    (same : h1 i%3=h1 (i+1)%3) : h1 i%3=0 := by
  by_cases zero : h1 i%3=0
  · exact zero
  · have p := nthPrime_strict (show 1<i+1 by omega)
    rw [nthPrime_one] at p
    have unit : ¬ 3∣2*h1 i := by
      intro bad
      have z := Nat.mod_eq_zero_of_dvd bad
      omega
    have grid (j : Nat) (hj : j<1) : 3∣h 1 (i+j) := by
      have e : j=0 := by omega
      subst j
      change 3∣absDiff (h1 i) (h1 (i+1))
      unfold absDiff
      omega
    have impossible := ShallowPrimes.prime_grid_length i 1 3 (by decide) p unit grid
    omega

/-- The exact raw source at depth two. No comparison with other raw
gaps in the cone is made. -/
def sourceTwo (i : Nat) : Nat := h1 (leaf h1 2 i)

/-- At least one unit is lost from any actual greedy source by depth two,
because the first sibling is a positive prime half-gap. -/
theorem row_two_source_loss_one (i : Nat) : h 2 i+1≤sourceTwo i := by
  let x := h1 i
  let y := h1 (i+1)
  let z := h1 (i+2)
  have hx : 0<x := SourceEscape.half_gap_pos i
  have hy : 0<y := SourceEscape.half_gap_pos (i+1)
  have hz : 0<z := SourceEscape.half_gap_pos (i+2)
  change absDiff (absDiff x y) (absDiff y z)+1≤
    h1 (if absDiff y z≤absDiff x y then (if y≤x then i else i+1)
      else (if z≤y then i+1 else i+2))
  by_cases c : absDiff y z≤absDiff x y
  · by_cases l : y≤x
    · rw [ite_eq_left c,ite_eq_left l]
      change _≤x
      unfold absDiff at *; omega
    · rw [ite_eq_left c,ite_eq_right l]
      change _≤y
      unfold absDiff at *; omega
  · by_cases l : z≤y
    · rw [ite_eq_right c,ite_eq_left l]
      change _≤y
      unfold absDiff at *; omega
    · rw [ite_eq_right c,ite_eq_right l]
      change _≤z
      unfold absDiff at *; omega

/-- A source not divisible by three loses at least two units by depth two. -/
theorem row_two_source_loss_two (i : Nat) (large : 4≤sourceTwo i)
    (nonzero : sourceTwo i%3≠0) : h 2 i+2≤sourceTwo i := by
  have unit : ¬3∣2*sourceTwo i := by
    intro dv
    have mod := Nat.mod_eq_zero_of_dvd dv
    omega
  have cap := SourceEscape.row_two_source_cap (sourceTwo i) i (by omega) unit
    (Nat.le_refl _)
  omega

/-- If the actual source is one modulo three, the first raw loss cannot
be one. A total loss of two would then require a repeated equal adjacent
half-gap of size two or the source itself, both impossible past three. -/
theorem row_two_source_loss_three (i : Nat) (large : 4≤sourceTwo i)
    (residue : sourceTwo i%3=1) : h 2 i+3≤sourceTwo i := by
  by_cases origin : i=0
  · subst i
    obtain ⟨x,y,z⟩ := first_half_gaps
    have impossible : sourceTwo 0=2 := by
      change h1 (if absDiff (h1 1) (h1 2)≤absDiff (h1 0) (h1 1) then
        (if h1 1≤h1 0 then 0 else 1) else (if h1 2≤h1 1 then 1 else 2))=2
      simp [x,y,z,absDiff]
    omega
  let x := h1 i
  let y := h1 (i+1)
  let z := h1 (i+2)
  have hx : 0<x := SourceEscape.half_gap_pos i
  have hy : 0<y := SourceEscape.half_gap_pos (i+1)
  have hz : 0<z := SourceEscape.half_gap_pos (i+2)
  have xy : x%3=y%3 → x%3=0 := adjacent_residue_obstruction i (by omega)
  have yz : y%3=z%3 → y%3=0 := adjacent_residue_obstruction (i+1) (by omega)
  change 4≤h1 (if absDiff y z≤absDiff x y then (if y≤x then i else i+1)
      else (if z≤y then i+1 else i+2)) at large
  change h1 (if absDiff y z≤absDiff x y then (if y≤x then i else i+1)
      else (if z≤y then i+1 else i+2))%3=1 at residue
  change absDiff (absDiff x y) (absDiff y z)+3≤
    h1 (if absDiff y z≤absDiff x y then (if y≤x then i else i+1)
      else (if z≤y then i+1 else i+2))
  by_cases c : absDiff y z≤absDiff x y
  · by_cases l : y≤x
    · simp only [ite_eq_left c,ite_eq_left l] at large residue ⊢
      change 4≤x at large
      change x%3=1 at residue
      change _≤x
      unfold absDiff at *; omega
    · simp only [ite_eq_left c,ite_eq_right l] at large residue ⊢
      change 4≤y at large
      change y%3=1 at residue
      change _≤y
      unfold absDiff at *; omega
  · by_cases l : z≤y
    · simp only [ite_eq_right c,ite_eq_left l] at large residue ⊢
      change 4≤y at large
      change y%3=1 at residue
      change _≤y
      unfold absDiff at *; omega
    · simp only [ite_eq_right c,ite_eq_right l] at large residue ⊢
      change 4≤z at large
      change z%3=1 at residue
      change _≤z
      unfold absDiff at *; omega

/-- Residue-sensitive loss from the actual greedy source: respectively
one, three and two units for source residues 0, 1 and 2 modulo three. -/
theorem row_two_source_residue_cap (i : Nat) (large : 4≤sourceTwo i) :
    h 2 i+(if sourceTwo i%3=0 then 1 else if sourceTwo i%3=2 then 2 else 3)≤sourceTwo i := by
  by_cases zero : sourceTwo i%3=0
  · simpa [zero] using row_two_source_loss_one i
  · by_cases two : sourceTwo i%3=2
    · simpa [zero,two] using row_two_source_loss_two i large zero
    · have one : sourceTwo i%3=1 := by omega
      simpa [zero,two] using row_two_source_loss_three i large one

end Conjecture.SourceResidueLoss
