import Conjecture.Bridge
import Conjecture.Edge
import Conjecture.DyadicFirewall

namespace Conjecture

theorem gilbreath_of_below_and_edge_certificates (X : Nat) (finite : GilbreathBelow X)
    (tail : ∀ s, primeCountBelow X ≤ s+2 → EdgeCertificate s) : GilbreathConjecture :=
  gilbreath_of_below_and_tail X finite
    (fun s hs => boundary_of_edgeCertificate (tail s hs))

/-- The next prime gap can be bounded independently using a predicted envelope.
All possible values in that envelope must pass the fixed-prefix test. -/
theorem gilbreath_of_below_and_interval_envelopes (X : Nat) (finite : GilbreathBelow X)
    (low high : Nat → Nat)
    (tail : ∀ s, primeCountBelow X ≤ s+2 →
      low s ≤ h1 s ∧ h1 s ≤ high s ∧
      (endpointBounds (endpointNeighbors h1 s 0) (low s) (high s)).2 ≤ 1) :
    GilbreathConjecture := by
  apply gilbreath_of_below_and_tail X finite
  intro s hs
  obtain ⟨hl, hu, hmax⟩ := tail s hs
  exact ((fixed_prefix_firewall_iff h1 s (low s) (high s) (Nat.le_trans hl hu)).mpr hmax)
    h1 (fun _ _ => rfl) hl hu

end Conjecture
