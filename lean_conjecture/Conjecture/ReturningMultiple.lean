import Conjecture.RecordLoss
import Conjecture.RootContent

namespace Conjecture.ReturningMultiple

open RecordLoss

/-- A first positive return to multiples of `D`, after an explicitly
nondivisible marker, permits additional nondivisible markers between the
original marker and the return. Zeroes are not such markers. -/
theorem first_return_marker (b : Nat → Nat) (D U0 S M : Nat)
    (before : U0<S) (marker : ¬ D∣b U0)
    (first : ∀ U, U0<U → U<S → ¬ (0<b U ∧ D∣b U))
    (late : M≤U0 ∨ ∃ U, M≤U ∧ U0<U ∧ U<S ∧ 0<b U) :
    ∃ U, M≤U ∧ U<S ∧ ¬ D∣b U := by
  rcases late with fit | ⟨U,fit,after,prior,pos⟩
  · exact ⟨U0,fit,before,marker⟩
  · exact ⟨U,fit,prior,fun div => first U after prior ⟨pos,div⟩⟩

/-- A finite two-loss certificate at the first positive return to a multiple
of D. It uses only an earlier nondivisor (or a later positive root before
the return), and a window at the designated cut which breaks every possible
intermediate divisor. The window length can depend on the return depth. -/
theorem returning_multiple_two_loss (D U0 S r L : Nat)
    (big : 2≤D) (before : U0<S) (marker : ¬ D∣h U0 0)
    (pos : 0<h S 0) (div : D∣h S 0)
    (first : ∀ U, U0<U → U<S → ¬ (0<h U 0 ∧ D∣h U 0))
    (late : r+L≤U0 ∨ ∃ U, r+L≤U ∧ U0<U ∧ U<S ∧ 0<h U 0)
    (breaks : ∀ j, j+L≤S-r → ∀ q, 2≤q → ∃ k≤L, ¬ q∣h r (j+k)) :
    h S 0+2≤h r (pathColumn h1 S r) := by
  obtain ⟨U,fit,prior,nd⟩ := first_return_marker (fun t => h t 0) D U0 S (r+L)
    before marker first late
  have nondiv : ¬ d h1 S 0∣d h1 U 0 := by
    intro hdiv
    exact nd (Nat.dvd_trans div hdiv)
  have tipbig := Nat.le_of_dvd pos div
  apply two_loss_window h1 S U r L fit (by omega) nondiv
  intro j hj q hq
  change h S 0≤q at hq
  exact breaks j (by omega) q (by omega)

/-- The fixed-cut version uses the original marker itself and requires no
positive visit in an intervening interval. -/
theorem returning_multiple_fixed_marker (D U0 S r L : Nat)
    (big : 2≤D) (before : U0<S) (marker : ¬ D∣h U0 0)
    (pos : 0<h S 0) (div : D∣h S 0) (fit : r+L≤U0)
    (breaks : ∀ j, j+L≤S-r → ∀ q, 2≤q → ∃ k≤L, ¬ q∣h r (j+k)) :
    h S 0+2≤h r (pathColumn h1 S r) := by
  have nondiv : ¬ d h1 S 0∣d h1 U0 0 := by
    intro hdiv
    exact marker (Nat.dvd_trans div hdiv)
  have tipbig := Nat.le_of_dvd pos div
  apply two_loss_window h1 S U0 r L fit (by omega) nondiv
  intro j hj q hq
  change h S 0≤q at hq
  exact breaks j (by omega) q (by omega)

/-- The prime-string exit hypothesis rules out an eventual common divisor
of the half-root itself, for every integer D≥2 (even or odd). -/
theorem late_half_root_nondivisible (exits : PhaseRecurrence.ClassExits)
    (D T : Nat) (big : 2≤D) : ∃ U, T≤U ∧ ¬ D∣h U 0 := by
  apply Classical.byContradiction
  intro absent
  have tail (t : Nat) (ht : T≤t) : D∣d h1 t 0 := by
    apply Classical.byContradiction
    intro nd
    exact absent ⟨t,ht,nd⟩
  have row := RootContent.temporal_dvd_horizontal h1 D T tail
  obtain ⟨m,w,seed,exitColor⟩ := exits D T big
  obtain ⟨j,_,miss⟩ := PrimeLandmarks.residue_change_forces_cell D T m w seed exitColor
  exact miss (row (m+j) T (Nat.le_refl T))

/-- If positive multiples recur, genuine first returns after a nondivisible
marker occur at arbitrarily late depths. This is a finite least witness,
not a bound on waiting times between visits. -/
theorem recurrent_positive_multiple_returns (exits : PhaseRecurrence.ClassExits)
    (D T : Nat) (big : 2≤D)
    (recurs : ∀ N, ∃ S, N≤S ∧ 0<h S 0 ∧ D∣h S 0) :
    ∃ U0 S, T≤U0 ∧ U0<S ∧ ¬ D∣h U0 0 ∧ 0<h S 0 ∧ D∣h S 0 ∧
      ∀ U, U0<U → U<S → ¬ (0<h U 0 ∧ D∣h U 0) := by
  obtain ⟨U0,late,marker⟩ := late_half_root_nondivisible exits D T big
  obtain ⟨S,fit,pos,div⟩ := recurs (U0+1)
  obtain ⟨R,⟨prior,positive,multiple⟩,least⟩ := least_nat_witness
    (P := fun t => U0<t ∧ 0<h t 0 ∧ D∣h t 0) ⟨S,by omega,pos,div⟩
  refine ⟨U0,R,late,prior,marker,positive,multiple,?_⟩
  intro U after earlier hit
  have le := least U ⟨after,hit.1,hit.2⟩
  omega

/-- Combining the unbounded returns with a fixed finite window criterion
gives unbounded depths at which the actual path has already lost two
units above the specified cut. -/
theorem recurrent_multiple_fixed_window_loss (exits : PhaseRecurrence.ClassExits)
    (D r L T : Nat) (big : 2≤D)
    (recurs : ∀ N, ∃ S, N≤S ∧ 0<h S 0 ∧ D∣h S 0)
    (breaks : ∀ S, T≤S → ∀ j, j+L≤S-r → ∀ q, 2≤q →
      ∃ k≤L, ¬ q∣h r (j+k)) :
    ∃ S, T≤S ∧ 0<h S 0 ∧ D∣h S 0 ∧
      h S 0+2≤h r (pathColumn h1 S r) := by
  obtain ⟨U0,S,late,prior,marker,pos,div,_⟩ :=
    recurrent_positive_multiple_returns exits D (max T (r+L)) big recurs
  refine ⟨S,by omega,pos,div,?_⟩
  exact returning_multiple_fixed_marker D U0 S r L big prior marker pos div
    (by omega) (breaks S (by omega))

/-- With a growing window, any positive visit between the required cutoff
and the return is sufficient. If it is at or before the original
nondivisible marker, that marker is already late enough; otherwise
minimality of the first return makes the positive visit nondivisible. -/
theorem recurrent_multiple_growing_window_loss (exits : PhaseRecurrence.ClassExits)
    (D r T : Nat) (L : Nat → Nat) (big : 2≤D)
    (recurs : ∀ N, ∃ S, N≤S ∧ 0<h S 0 ∧ D∣h S 0)
    (visits : ∀ S, T≤S → ∃ U, r+L S≤U ∧ U<S ∧ 0<h U 0)
    (breaks : ∀ S, T≤S → ∀ j, j+L S≤S-r → ∀ q, 2≤q →
      ∃ k≤L S, ¬ q∣h r (j+k)) :
    ∃ S, T≤S ∧ 0<h S 0 ∧ D∣h S 0 ∧
      h S 0+2≤h r (pathColumn h1 S r) := by
  obtain ⟨U0,S,late,prior,marker,pos,div,first⟩ :=
    recurrent_positive_multiple_returns exits D T big recurs
  have after : T≤S := by omega
  refine ⟨S,after,pos,div,?_⟩
  apply returning_multiple_two_loss D U0 S r (L S) big prior marker pos div first _
    (breaks S after)
  by_cases fit : r+L S≤U0
  · exact Or.inl fit
  · obtain ⟨U,cut,earlier,positive⟩ := visits S after
    exact Or.inr ⟨U,cut,by omega,earlier,positive⟩

end Conjecture.ReturningMultiple
