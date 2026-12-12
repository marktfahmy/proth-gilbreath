import Conjecture.Erosion

namespace Conjecture

theorem d_restart (a : Nat → Nat) (r t i : Nat) :
    d a (r+t) i = d (d a r) t i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    change absDiff (d a (r+t) i) (d a (r+t) (i+1)) = _
    rw [ih, ih]
    rfl

theorem binary_cone (a : Nat → Nat) (t i : Nat)
    (H : ∀ j, i ≤ j → j ≤ i+t → a j ≤ 1) : d a t i ≤ 1 := by
  induction t generalizing i with
  | zero => exact H i (by omega) (by omega)
  | succ t ih =>
    have hl := ih i (by intro j hj hk; exact H j hj (by omega))
    have hr := ih (i+1) (by intro j hj hk; exact H j (by omega) (by omega))
    simp only [d, absDiff]
    omega

/-- Every sibling encountered from the right endpoint to the apex is binary. -/
def BinaryEdge (a : Nat → Nat) : Nat → Nat → Prop
  | 0, _ => True
  | t+1, i => BinaryEdge a t (i+1) ∧ d a t i ≤ 1

/-- Number of odd siblings along the distinguished diagonal. Only input bits are used. -/
def edgeOnes (a : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | t+1, i => edgeOnes a t (i+1) + bitRow a t i

theorem binaryEdge_of_interior (a : Nat → Nat) (t i : Nat)
    (H : ∀ j, i ≤ j → j < i+t → a j ≤ 1) : BinaryEdge a t i := by
  induction t generalizing i with
  | zero => trivial
  | succ t ih =>
    exact ⟨ih (i+1) (by intro j h k; exact H j (by omega) (by omega)),
      binary_cone a t i (by intro j h k; exact H j h (by omega))⟩

/-- Exact surviving amplitude above the binary range. The new endpoint is unrestricted. -/
theorem residual_on_binary_edge (a : Nat → Nat) (t i : Nat) (B : BinaryEdge a t i) :
    d a t i - 1 = a (i+t) - 1 - edgeOnes a t i := by
  induction t generalizing i with
  | zero => simp [d, edgeOnes]
  | succ t ih =>
    obtain ⟨br, bl⟩ := B
    have hright := ih (i+1) br
    rw [show i+1+t = i+(t+1) by omega] at hright
    simp only [d, edgeOnes, bitRow_exact, absDiff]
    omega

theorem binary_edge_threshold (a : Nat → Nat) (t i : Nat) (B : BinaryEdge a t i) :
    d a t i ≤ 1 ↔ a (i+t) ≤ 1 + edgeOnes a t i := by
  have := residual_on_binary_edge a t i B
  omega

/-- A cut in the first half of the cone. This restricts the certificate to rows
strictly above the apex at every positive depth. -/
def EdgeCertificate (s : Nat) : Prop :=
  ∃ r t, r+t = s ∧ r ≤ t ∧ BinaryEdge (h r) t 0 ∧ h r t ≤ 1 + edgeOnes (h r) t 0

theorem boundary_of_edgeCertificate {s : Nat} (H : EdgeCertificate s) : h s 0 ≤ 1 := by
  obtain ⟨r,t,rfl,_,hb,hx⟩ := H
  change d h1 (r+t) 0 ≤ 1
  rw [d_restart]
  apply (binary_edge_threshold (h r) t 0 hb).mpr
  simpa using hx

theorem gilbreath_of_binary_edges (H : ∀ s, EdgeCertificate s) : GilbreathConjecture :=
  gilbreath_iff_boundary.mpr (fun s => boundary_of_edgeCertificate (H s))

theorem not_gilbreath_of_binary_edge_overload (r t : Nat)
    (hb : BinaryEdge (h r) t 0) (hx : 1 + edgeOnes (h r) t 0 < h r t) :
    ¬ GilbreathConjecture := by
  intro hg
  have hall := gilbreath_iff_boundary.mp hg (r+t)
  unfold h at hall
  rw [d_restart] at hall
  have hl := (binary_edge_threshold (h r) t 0 hb).mp hall
  simp only [Nat.zero_add] at hl
  omega

end Conjecture
