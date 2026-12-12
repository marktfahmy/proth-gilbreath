import Gilbreath.Triangle

namespace Gilbreath.FinalCoverage

/-- main.cu:525,553-563, including the no-work case. -/
def finalBlocks (total : Nat) : Nat :=
  if total = 0 then 0 else if total ≤ 4352 then 1 else (total - 4352 + 1023) / 1024

def lastStart (total : Nat) : Nat := 1024 * (finalBlocks total - 1)

/-- Five inactive screens require full input for the fifth screen. -/
def CanSkipLast (total screenSteps : Nat) : Prop :=
  lastStart total + 5120 + screenSteps ≤ total

theorem zero_blocks : finalBlocks 0 = 0 := by decide

theorem positive_blocks {total : Nat} (h : 0 < total) : 0 < finalBlocks total := by
  unfold finalBlocks
  split <;> (try split) <;> omega

theorem small_last_start {total : Nat} (h : total ≤ 4352) : lastStart total = 0 := by
  unfold lastStart finalBlocks
  split <;> simp_all

theorem large_final_suffix {total : Nat} (h : 4352 < total) :
    lastStart total + 4352 < total ∧ total ≤ lastStart total + 5376 := by
  unfold lastStart finalBlocks
  split <;> (try split) <;> omega

theorem last_input_covers_suffix {total : Nat} (h : 0 < total) :
    lastStart total < total ∧ total ≤ lastStart total + 5376 := by
  by_cases hs : total ≤ 4352
  · rw [small_last_start hs]
    omega
  · have hh := large_final_suffix (by omega : 4352 < total)
    omega

theorem final_384_must_queue {total : Nat} (h : 0 < total) : ¬ CanSkipLast total 384 := by
  have hb := (last_input_covers_suffix h).2
  unfold CanSkipLast
  omega

/-- Equality is possible with the 256-step screen; it is not an uncovered tail. -/
theorem final_256_skip_is_exact_suffix {total : Nat} (h : 0 < total)
    (hs : CanSkipLast total 256) : total = lastStart total + 5376 := by
  have hb := (last_input_covers_suffix h).2
  unfold CanSkipLast at hs
  omega

theorem final_256_skip_iff {total : Nat} (h : 0 < total) :
    CanSkipLast total 256 ↔ ∃ q : Nat, 5 ≤ q ∧ total = 1024*q + 256 := by
  constructor
  · intro hs
    have he := final_256_skip_is_exact_suffix h hs
    refine ⟨finalBlocks total + 4, ?_, ?_⟩
    · have := positive_blocks h
      omega
    · unfold lastStart at he
      have := positive_blocks h
      omega
  · rintro ⟨q, hq, ht⟩
    unfold CanSkipLast lastStart finalBlocks
    split <;> (try split) <;> omega

theorem small_final_must_queue {total s : Nat} (hs : 256 ≤ s)
    (ht : total ≤ 4352) : ¬ CanSkipLast total s := by
  unfold CanSkipLast
  rw [small_last_start ht]
  omega

/-- Exact correspondence of each initial index to a core block, or to the final suffix. -/
theorem block_or_final_suffix {total i : Nat} (_ht : 0 < total) (hi : i < total) :
    (∃ b, b + 1 < finalBlocks total ∧ 1024*b ≤ i ∧ i < 1024*(b+1)) ∨
    (lastStart total ≤ i ∧ i < total) := by
  by_cases hl : i < lastStart total
  · left
    refine ⟨i/1024, ?_, ?_, ?_⟩
    · unfold lastStart at hl
      omega
    · omega
    · omega
  · exact Or.inr ⟨by omega, hi⟩

/-- Geometry of complete five-block screen coverage on the exceptional skipped tail. -/
theorem skipped_final_binary (a : Nat → Nat) {total s : Nat}
    (ht : 0 < total) (hs : s = 256 ∨ s = 384) (skip : CanSkipLast total s)
    (screens : ∀ d, d < 5 → BinaryOn (row a s) (lastStart total + 1024*d) 1024) :
    BinaryOn (row a s) (lastStart total) (total - lastStart total - s) := by
  have he : s = 256 := by
    rcases hs with h | h
    · exact h
    · subst s
      exact False.elim (final_384_must_queue ht skip)
  subst s
  have hlen := final_256_skip_is_exact_suffix ht skip
  intro i hlo hhi
  let d := (i - lastStart total) / 1024
  apply screens d (by dsimp [d]; omega) i
  · dsimp [d]
    omega
  · dsimp [d]
    omega

/-- Once the whole final shrinking suffix is binary, later rows retain that coverage. -/
theorem final_suffix_lift (a : Nat → Nat) {total s k : Nat} (hsk : s ≤ k)
    (verified : BinaryOn (row a s) (lastStart total) (total - lastStart total - s)) :
    BinaryOn (row a k) (lastStart total) (total - lastStart total - k) := by
  have hb := binary_propagation (row a s) (lastStart total)
    (total - lastStart total - s) (k-s) verified
  have he : s + (k-s) = k := by omega
  have hl : total - lastStart total - s - (k-s) = total - lastStart total - k := by omega
  intro i hi hj
  have hh := hb i hi (by omega)
  rw [← row_add, he] at hh
  exact hh

/-- This is a geometric assembly lemma. The local verification premises must be supplied
    by separate kernel-refinement theorems; no CUDA correctness is assumed implicitly. -/
theorem final_domain_covered (a : Nat → Nat) {total k : Nat}
    (cores : ∀ b, b + 1 < finalBlocks total →
      ∀ i, 1024*b ≤ i → i < 1024*(b+1) → i + k < total → row a k i ≤ 1)
    (last : BinaryOn (row a k) (lastStart total) (total - lastStart total - k)) :
    BinaryOn (row a k) 0 (total-k) := by
  intro i _ hi
  have ht : 0 < total := by omega
  rcases block_or_final_suffix ht (by omega : i < total) with hc | hl
  · obtain ⟨b, hb, hbi, hib⟩ := hc
    exact cores b hb i hbi hib (by omega)
  · exact last i hl.1 (by omega)

end Gilbreath.FinalCoverage
