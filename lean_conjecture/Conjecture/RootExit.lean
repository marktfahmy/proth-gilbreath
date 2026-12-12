import Conjecture.RootWindows
import Conjecture.PrimeLandmarks

namespace Conjecture.RootExit

open RootContent RootWindows

/-- Divisibility on a finite vertical interval propagates to the entire
triangular region bounded by that interval, including its far edge. -/
theorem temporal_dvd_horizontal_bounded (a : Nat → Nat) (q T E : Nat)
    (vertical : ∀ t, T≤t → t≤E → q∣d a t 0) :
    ∀ i t, T≤t → t+i≤E → q∣d a t i := by
  intro i
  induction i with
  | zero =>
    intro t lo hi
    exact vertical t lo (by omega)
  | succ i ih =>
    intro t lo hi
    have left := ih t lo (by omega)
    have diff := ih (t+1) (by omega) (by omega)
    change q∣absDiff (d a t i) (d a t (i+1)) at diff
    by_cases le : d a t i≤d a t (i+1)
    · simp only [absDiff,Nat.sub_eq_zero_of_le le,Nat.zero_add] at diff
      exact Nat.sub_add_cancel le ▸ Nat.dvd_add diff left
    · have ge := Nat.le_of_not_ge le
      simp only [absDiff,Nat.sub_eq_zero_of_le ge,Nat.add_zero] at diff
      exact (Nat.dvd_sub_iff_right ge left).mp diff

/-- Number of odd half-roots on the half-open interval [T,T+n). -/
def oddHalfCount (T : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => oddHalfCount T n + h (T+n) 0%2

/-- Until the cap-three full root reaches three or a unit, each odd
half-root consumes at least two units of its initial size. -/
theorem capped_odd_descent (T U : Nat) (fit : T≤U)
    (avoid : ∀ t, T≤t → t≤U → fullRoot t≠1)
    (cap : ∀ t, T≤t → t<U → h t 0≤3)
    (large : 3<fullRoot U) :
    fullRoot U+2*oddHalfCount T (U-T)≤fullRoot T := by
  have above (t : Nat) (lo : T≤t) (hi : t≤U) : 5≤fullRoot t := by
    have order := capped_root_nonincrease t U hi
      (fun j jl ju => avoid j (by omega) (by omega))
      (fun j jl ju => cap j (by omega) ju)
    have odd : fullRoot t%2=1 := prime_left_odd (by omega)
    omega
  have go (n : Nat) (inside : T+n≤U) :
      fullRoot (T+n)+2*oddHalfCount T n≤fullRoot T := by
    induction n with
    | zero => simp [oddHalfCount]
    | succ n ih =>
      have earlier := ih (by omega)
      have high := above (T+n) (by omega) (by omega)
      have small := cap (T+n) (by omega) (by omega)
      have next := prime_left_step (T+n)
      change fullRoot (T+n+1)=absDiff (fullRoot (T+n)) (2*h (T+n) 0) at next
      unfold absDiff at next
      rw [show T+(n+1)=T+n+1 by omega,oddHalfCount]
      omega
  simpa only [Nat.add_sub_cancel' fit] using go (U-T) (by omega)

/-- An explicit odd-visit count certifies either an individual unit
already in the interval or a full root at most three at its end. -/
theorem capped_odd_descent_or_unit (T U : Nat) (fit : T≤U)
    (cap : ∀ t, T≤t → t<U → h t 0≤3)
    (many : fullRoot T<5+2*oddHalfCount T (U-T)) :
    (∃ t, T≤t ∧ t≤U ∧ fullRoot t=1) ∨ fullRoot U≤3 := by
  apply Classical.byContradiction
  intro absent
  have avoid (t : Nat) (lo : T≤t) (hi : t≤U) : fullRoot t≠1 :=
    fun eq => absent (Or.inl ⟨t,lo,hi,eq⟩)
  have big : 3<fullRoot U := by
    apply Nat.lt_of_not_ge
    intro small
    exact absent (Or.inr small)
  have bound := capped_odd_descent T U fit avoid cap big
  have odd : fullRoot U%2=1 := prime_left_odd (by omega)
  omega

/-- On a cap-three interval beginning with a full root at most three,
one actual mod-six prime-string exit fitting within the temporal
triangle forces an individual full root equal to one. -/
theorem capped_three_exit_unit (U E m w : Nat)
    (small : fullRoot U≤3)
    (cap : ∀ t, U≤t → t<E → h t 0≤3)
    (fit : U+m+w≤E)
    (seed : ∀ j≤U, nthPrime (m+1+j)%6=nthPrime (m+1)%6)
    (exitColor : nthPrime (m+1+U+w)%6≠nthPrime (m+1)%6) :
    ∃ t, U≤t ∧ t≤E ∧ fullRoot t=1 := by
  apply Classical.byContradiction
  intro absent
  have avoid (t : Nat) (lo : U≤t) (hi : t≤E) : fullRoot t≠1 :=
    fun eq => absent ⟨t,lo,hi,eq⟩
  have fixed (t : Nat) (lo : U≤t) (hi : t≤E) : fullRoot t=3 := by
    have bound := capped_root_nonincrease U t lo
      (fun j jl ju => avoid j jl (by omega))
      (fun j jl ju => cap j jl (by omega))
    have odd : fullRoot t%2=1 := prime_left_odd (by omega)
    have ne := avoid t lo hi
    omega
  have vertical (t : Nat) (lo : U+1≤t) (hi : t≤E+1) : 3∣d nthPrime t 0 := by
    have val := fixed (t-1) (by omega) (by omega)
    change d nthPrime (t-1+1) 0=3 at val
    rw [show t-1+1=t by omega] at val
    rw [val]
    exact Nat.dvd_refl _
  obtain ⟨j,jw,notDiv⟩ := PrimeLandmarks.residue_change_forces_cell 3 U m w seed exitColor
  have div := temporal_dvd_horizontal_bounded nthPrime 3 (U+1) (E+1) vertical
    (m+j+1) (U+1) (by omega) (by omega)
  rw [prime_tail_half U (m+j)] at div
  have cop : Nat.Coprime 3 2 := by decide
  exact notDiv (cop.dvd_of_dvd_mul_left div)

/-- Complete finite certificate. First count odd half-roots up to U
under a cap of three. A single real mod-six exit at U, within the
specified remaining time interval, then forces a unit. -/
theorem capped_odd_exit_unit (T U E m w : Nat) (ordered : T≤U)
    (cap : ∀ t, T≤t → t<E → h t 0≤3)
    (many : fullRoot T<5+2*oddHalfCount T (U-T))
    (fit : U+m+w≤E)
    (seed : ∀ j≤U, nthPrime (m+1+j)%6=nthPrime (m+1)%6)
    (exitColor : nthPrime (m+1+U+w)%6≠nthPrime (m+1)%6) :
    ∃ t, T≤t ∧ t≤E ∧ fullRoot t=1 := by
  rcases capped_odd_descent_or_unit T U ordered
    (fun t lo hi => cap t lo (by omega)) many with unit|small
  · obtain ⟨t,lo,hi,eq⟩ := unit
    exact ⟨t,lo,by omega,eq⟩
  · obtain ⟨t,lo,hi,eq⟩ := capped_three_exit_unit U E m w small
      (fun t lo hi => cap t (by omega) hi) fit seed exitColor
    exact ⟨t,by omega,hi,eq⟩

end Conjecture.RootExit
