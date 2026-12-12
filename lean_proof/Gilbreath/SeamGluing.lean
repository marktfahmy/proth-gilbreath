import Gilbreath.Triangle

namespace Gilbreath

/-- A window computation needs exactly the closed dependency cone i..i+s. -/
theorem local_window_row (global window : Nat → Nat) (offset extent s i : Nat)
    (agree : ∀ j, j < extent → window j = global (offset+j))
    (halo : i+s < extent) : row window s i = row global s (offset+i) := by
  rw [← row_shift global offset s i]
  apply row_locality
  intro j _ hj
  exact agree j (by omega)

/-- Gluing uses every input value on each dependency interval. Matching only
    first, last, count, or a digest is deliberately insufficient here. -/
theorem finite_seam_gluing (global : Nat → Nat) (blocks K lo len : Nat)
    (window : Fin blocks → Nat → Nat)
    (offset core depth : Fin blocks → Nat)
    (depthBound : ∀ b, depth b ≤ K)
    (agree : ∀ b j, j < core b + K → window b j = global (offset b+j))
    (settled : ∀ b, BinaryOn (row (window b) (depth b)) 0
      (core b + K - depth b))
    (coverage : ∀ i, lo ≤ i → i < lo+len →
      ∃ b : Fin blocks, offset b ≤ i ∧ i < offset b + core b) :
    BinaryOn (row global K) lo len := by
  intro i hi hj
  obtain ⟨b, hbi, hib⟩ := coverage i hi hj
  have hdepth := depthBound b
  have hp := binary_propagation (row (window b) (depth b)) 0
    (core b+K-depth b) (K-depth b) (settled b)
  have hv := hp (i-offset b) (by omega) (by omega)
  rw [← row_add] at hv
  have he : depth b + (K-depth b) = K := by have := depthBound b; omega
  rw [he] at hv
  have hl := local_window_row global (window b) (offset b) (core b+K) K
    (i-offset b) (agree b) (by omega)
  have hei : offset b + (i-offset b) = i := by omega
  rw [hei] at hl
  rw [← hl]
  exact hv

/-- Explicit interval union for two adjacent domains, with no omitted seam. -/
theorem binaryOn_append (a : Nat → Nat) (lo left right : Nat)
    (hl : BinaryOn a lo left) (hr : BinaryOn a (lo+left) right) :
    BinaryOn a lo (left+right) := by
  intro i hi hj
  by_cases h : i < lo+left
  · exact hl i hi h
  · exact hr i (by omega) (by omega)

end Gilbreath
