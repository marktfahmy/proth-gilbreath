import Conjecture.RecordLoss
import Conjecture.SourceResidueLoss
import Conjecture.RootContent
import Conjecture.ReturningMultiple

namespace Conjecture.ExcursionSource

open GreedyFootprint RecordLoss SourceResidueLoss RootContent

private theorem row_three_origin : h 3 0=1 := by
  have last : h1 3=1 := by
    have a := primesBelow_get (X:=14) (i:=4) (by decide)
    have b := primesBelow_get (X:=14) (i:=5) (by decide)
    change (nthPrime 5 - nthPrime 4)/2=1
    rw [←a,←b]
    decide
  obtain ⟨a,b,c⟩ := first_half_gaps
  change absDiff (absDiff (absDiff (h1 0) (h1 1)) (absDiff (h1 1) (h1 2)))
    (absDiff (absDiff (h1 1) (h1 2)) (absDiff (h1 2) (h1 3)))=1
  rw [a,b,c,last]
  decide

/-- A half-root of at least four needs an ordinary source gap of at least
sixteen, even if earlier roots have already failed. -/
theorem excursion_source_eight (S : Nat) (large : 4≤h S 0) :
    8≤h1 (leaf h1 S 0) := by
  have fit : 3≤S := by
    apply Nat.le_of_not_gt
    intro tiny
    have bound := (gilbreathBelow_iff_boundary 256).mp gilbreathBelow_256 S
    have count : 5<primeCountBelow 256 := by decide +kernel
    have := bound (by omega)
    omega
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le fit
  apply Nat.le_of_not_gt
  intro small
  have upper := strict_source_cap h1 3 7 4 t SourceEscape.row_three_seven_source
    (by change ¬ 4 ∣ h 3 0; rw [row_three_origin]; decide) (by omega)
  change h (3+t) 0<4 at upper
  omega

/-- On a tail with no full-root unit there are arbitrarily late strict
rises supplied by individual ordinary prime gaps of at least sixteen. -/
theorem unit_free_large_sources (exits : PhaseRecurrence.ClassExits)
    (T : Nat) (avoid : ∀ t, T≤t → fullRoot t≠1) (L : Nat) :
    ∃ t, max T L≤t ∧ fullRoot t<h t 0 ∧ 8≤h1 (leaf h1 t 0) := by
  obtain ⟨t,fit,rise,large⟩ := prime_unit_free_strict_rise exits T avoid L
  exact ⟨t,fit,rise,excursion_source_eight t large⟩

/-- The loss at depth two depends on the actual greedy source, with a
further unit forced by the canonical left entry at that depth. -/
theorem apex_source_residue_bound (S : Nat) (fit : 2≤S) (bad : 2≤h S 0) :
    let G := h1 (leaf h1 S 0)
    h S 0+1+(if G%3=0 then 1 else if G%3=2 then 2 else 3)≤G := by
  let i := pathColumn h1 S 2
  have same : sourceTwo i=h1 (leaf h1 S 0) := by
    change h1 (leaf h1 2 (leaf (d h1 2) (S-2) 0))=_
    rw [←leaf_restart,show 2+(S-2)=S by omega]
  have large := SourceEscape.prime_failure_source_half_gap_ge_five S bad
  have cap := row_two_source_residue_cap i (by omega)
  rw [same] at cap
  have marker : ¬ d h1 S 0 ∣ d h1 2 0 := by
    change ¬ h S 0 ∣ h 2 0
    rw [SourceEscape.row_two_origin]
    intro dvd
    have := Nat.eq_one_of_dvd_one dvd
    omega
  have lost := marker_loss h1 S 2 fit marker
  change h S 0+1≤h 2 i at lost
  exact Nat.le_trans (Nat.add_le_add_right lost _) cap

/-- A finite test for the two further units of loss beyond row two. The
window modulus varies with the path and can be arbitrarily large. -/
theorem marked_source_residue_bound (S U L : Nat) (fit : 2+L≤U) (us : U≤S)
    (bad : 2≤h S 0) (marker : ¬ h S 0∣h U 0)
    (breaks : ∀ j≤S-U, ∀ D, 2≤D → ∃ k≤L, ¬ D∣h 2 (j+k)) :
    let G := h1 (leaf h1 S 0)
    h S 0+2+(if G%3=0 then 1 else if G%3=2 then 2 else 3)≤G := by
  let i := pathColumn h1 S 2
  have same : sourceTwo i=h1 (leaf h1 S 0) := by
    change h1 (leaf h1 2 (leaf (d h1 2) (S-2) 0))=_
    rw [←leaf_restart,show 2+(S-2)=S by omega]
  have large := SourceEscape.prime_failure_source_half_gap_ge_five S bad
  have cap := row_two_source_residue_cap i (by omega)
  rw [same] at cap
  have lost := two_loss_window h1 S U 2 L fit us marker
    (fun j hj D hD => breaks j hj D (Nat.le_trans bad hD))
  change h S 0+2≤h 2 i at lost
  exact Nat.le_trans (Nat.add_le_add_right lost _) cap

/-- A bound at one fixed cut for the descendants of individual small gaps
gives a lower bound on sources of recurrent positive multiples of D. -/
theorem recurrent_multiple_source_above (exits : PhaseRecurrence.ClassExits)
    (D r G T : Nat) (L : Nat → Nat) (big : 2≤D)
    (recurs : ∀ N, ∃ S, N≤S ∧ 0<h S 0 ∧ D∣h S 0)
    (visits : ∀ S, T≤S → ∃ U, r+L S≤U ∧ U<S ∧ 0<h U 0)
    (breaks : ∀ S, T≤S → ∀ j, j+L S≤S-r → ∀ q, 2≤q →
      ∃ k≤L S, ¬ q∣h r (j+k))
    (cap : ∀ i, h1 (leaf h1 r i)≤G → h r i<D+2) :
    ∃ S, T≤S ∧ 0<h S 0 ∧ D∣h S 0 ∧ G<h1 (leaf h1 S 0) := by
  obtain ⟨S,late,pos,div,loss⟩ :=
    ReturningMultiple.recurrent_multiple_growing_window_loss exits D r T L
      big recurs visits breaks
  refine ⟨S,late,pos,div,?_⟩
  obtain ⟨U,fit,prior,_⟩ := visits S late
  have size := Nat.le_of_dvd pos div
  apply Nat.lt_of_not_ge
  intro small
  have same : leaf h1 r (pathColumn h1 S r)=leaf h1 S 0 := by
    unfold pathColumn
    rw [←leaf_restart,show r+(S-r)=S by omega]
  have upper := cap (pathColumn h1 S r) (by rwa [same])
  omega

end Conjecture.ExcursionSource
