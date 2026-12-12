import Conjecture.SourceEscape

namespace Conjecture.RecordLoss

open GreedyFootprint

/-- Column of the actual larger-parent path from the height-S left entry
when it crosses row r. -/
def pathColumn (a : Nat → Nat) (S r : Nat) : Nat :=
  leaf (d a r) (S-r) 0

theorem pathColumn_fit (a : Nat → Nat) (S r : Nat) :
    pathColumn a S r≤S-r := by
  simpa [pathColumn] using (leaf_bounds (d a r) (S-r) 0).2.1

theorem path_restart (a : Nat → Nat) (S r U : Nat)
    (ru : r≤U) (us : U≤S) :
    pathColumn a S r = leaf (d a r) (U-r) (pathColumn a S U) := by
  unfold pathColumn
  rw [show S-r=(U-r)+(S-U) by omega,leaf_restart]
  rw [show d (d a r) (U-r)=d a U from funext (fun i => by rw [← d_restart,show r+(U-r)=U by omega])]

/-- A nondivisible prior vertical marker forces a strict amplitude
increase on the larger-parent path before crossing the marker row. -/
theorem marker_loss (a : Nat → Nat) (S U : Nat) (fit : U≤S)
    (marker : ¬ d a S 0 ∣ d a U 0) :
    d a S 0+1≤d a U (pathColumn a S U) := by
  let b := d a U
  let j := pathColumn a S U
  have tip : d b (S-U) 0=d a S 0 := by rw [← d_restart,show U+(S-U)=S by omega]
  have bound := (leaf_bounds b (S-U) 0).2.2
  change d b (S-U) 0≤d a U j at bound
  rw [tip] at bound
  apply Nat.le_of_not_gt
  intro small
  change d a U j<d a S 0+1 at small
  have equal : b (leaf b (S-U) 0)=d b (S-U) 0 := by
    change d a U j=d b (S-U) 0
    rw [tip]
    omega
  have div := lossless_divides b (S-U) 0 equal 0 (by omega) (by omega)
  rw [tip] at div
  exact marker div

/-- Two disjoint path segments pay at least one unit of amplitude loss
each: the upper segment from a nondivisible vertical marker, and the
lower segment from one nondivisor in a row-r window. Only the actual
path value at the intermediate cut is tested for the second loss. -/
theorem two_loss_on_path (a : Nat → Nat) (S U r L : Nat)
    (fit : r+L≤U) (us : U≤S)
    (marker : ¬ d a S 0 ∣ d a U 0)
    (breaks : ∃ k≤L,
      ¬ d a U (pathColumn a S U) ∣ d a r (pathColumn a S U+k)) :
    d a S 0+2≤d a r (pathColumn a S r) := by
  let j := pathColumn a S U
  let b := d a r
  have first := marker_loss a S U us marker
  have tip : d b (U-r) j=d a U j := by rw [←d_restart,show r+(U-r)=U by omega]
  have restarted := path_restart a S r U (by omega) us
  change pathColumn a S r=leaf b (U-r) j at restarted
  have bound := (leaf_bounds b (U-r) j).2.2
  rw [tip] at bound
  rw [← restarted] at bound
  change d a U j≤d a r (pathColumn a S r) at bound
  apply Nat.le_of_not_gt
  intro small
  have eq : b (leaf b (U-r) j)=d b (U-r) j := by
    rw [← restarted,tip]
    change d a r (pathColumn a S r)=d a U j
    change d a S 0+1≤d a U j at first
    omega
  obtain ⟨k,hk,nd⟩ := breaks
  have div := lossless_divides b (U-r) j eq (j+k) (by omega) (by omega)
  rw [tip] at div
  exact nd div

/-- A uniform but finite window criterion, testing only starting columns
which the greedy path can actually meet at the intermediate marker row. -/
theorem two_loss_window (a : Nat → Nat) (S U r L : Nat)
    (fit : r+L≤U) (us : U≤S)
    (marker : ¬ d a S 0 ∣ d a U 0)
    (breaks : ∀ j≤S-U, ∀ D, d a S 0≤D →
      ∃ k≤L, ¬ D ∣ d a r (j+k)) :
    d a S 0+2≤d a r (pathColumn a S r) := by
  apply two_loss_on_path a S U r L fit us marker
  have first := marker_loss a S U us marker
  exact breaks _ (pathColumn_fit a S U) _ (by omega)

/-- The fixed-cut cap can be on descendants of small sources, rather
than a cap on every entry of the entire cut row. -/
theorem two_loss_source_cap (a : Nat → Nat) (S U r L G C : Nat)
    (fit : r+L≤U) (us : U≤S)
    (marker : ¬ d a S 0 ∣ d a U 0)
    (breaks : ∀ j≤S-U, ∀ D, d a S 0≤D →
      ∃ k≤L, ¬ D ∣ d a r (j+k))
    (cap : ∀ i≤S-r, a (leaf a r i)≤G → d a r i≤C)
    (small : a (leaf a S 0)≤G) :
    d a S 0+2≤C := by
  have lower := two_loss_window a S U r L fit us marker breaks
  have eq : leaf a S 0=leaf a r (pathColumn a S r) := by
    unfold pathColumn
    conv => lhs; rw [show S=r+(S-r) by omega,leaf_restart]
  rw [eq] at small
  exact Nat.le_trans lower (cap _ (pathColumn_fit a S r) small)

/-- At a canonical horizon where a prior unit has been recorded, the
same two-loss test excludes any failed half-apex from a path capped by
three at the fixed cut. -/
theorem no_failure_two_loss (S U r L G : Nat)
    (fit : r+L≤U) (us : U≤S)
    (marker : h U 0=1)
    (breaks : ∀ j≤S-U, ∀ D, 2≤D → ∃ k≤L, ¬ D ∣ h r (j+k))
    (cap : ∀ i≤S-r, h1 (leaf h1 r i)≤G → h r i≤3)
    (small : h1 (leaf h1 S 0)≤G) :
    h S 0≤1 := by
  apply Nat.le_of_not_gt
  intro bad
  have nd : ¬ d h1 S 0 ∣ d h1 U 0 := by
    intro div
    change h S 0 ∣ h U 0 at div
    rw [marker] at div
    have := Nat.eq_one_of_dvd_one div
    omega
  have lower := two_loss_source_cap h1 S U r L G 3 fit us nd
    (fun j hj D hd => breaks j hj D (by change h S 0≤D at hd; omega)) cap small
  change h S 0+2≤3 at lower
  omega

end Conjecture.RecordLoss
