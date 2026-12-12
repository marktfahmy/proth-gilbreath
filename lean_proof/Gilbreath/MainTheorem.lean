import Gilbreath.Triangle
import Gilbreath.SeamGluing
import Gilbreath.FinalCoverage
import Gilbreath.Trace

namespace Gilbreath

/-- Mathematical assembly only. This theorem does not assert refinement of the
    CUDA program, base-prime generator, checkpoint parser, or host scheduler.
    M is the number of prime entries; K is the one-based half-gap settlement row.
    The CPU premise checks the first column through row 4096 where it exists. -/
theorem gilbreath_of_local_settlement
    (p : Nat → Nat) (M K blocks : Nat) (hM : 2 ≤ M)
    (hK : 1 ≤ K) (hKmax : K ≤ 4096)
    (ordered : ∀ i, i < M-2 → p (i+1) ≤ p (i+2))
    (odd : ∀ i, i ≤ M-2 → p (i+1) % 2 = 1)
    (cpu : ∀ k, 1 ≤ k → k ≤ 4096 → k < M → row p k 0 = 1)
    (window : Fin blocks → Nat → Nat)
    (offset core steps : Fin blocks → Nat)
    (depthBound : ∀ b, steps b ≤ K-1)
    (agree : ∀ b j, j < core b + (K-1) → window b j = halfGap p (offset b+j))
    (localBinary : ∀ b, BinaryOn (row (window b) (steps b)) 0
      (core b + (K-1) - steps b))
    (coverage : ∀ i, i < M-2-(K-1) →
      ∃ b : Fin blocks, offset b ≤ i ∧ i < offset b + core b) :
    ∀ k, 1 ≤ k → k < M → row p k 0 = 1 := by
  have binary := finite_seam_gluing (halfGap p) blocks (K-1) 0 (M-2-(K-1))
    window offset core steps depthBound agree localBinary
    (by intro i _ hi; exact coverage i (by omega))
  have h := finite_prime_first_column_reduction_on p (K-1) (M-2) ordered odd
    (by
      intro s hs hn
      exact cpu (s+1) (by omega) (by omega) (by omega)) binary
  intro k hk hkm
  have he : k-1+1 = k := by omega
  simpa only [he] using h (k-1) (by omega)

end Gilbreath
