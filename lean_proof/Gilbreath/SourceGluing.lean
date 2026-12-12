import Gilbreath.CpuInitialization
import Gilbreath.SeamGluing

namespace Gilbreath.SourceGluing
open Gilbreath Gilbreath.Problem Gilbreath.HostCoverage

/-- Every generated task is an actual nonempty clipped core. -/
theorem task_member_bounds (X nseg sid L : Nat) (t : Task)
    (hm : t ∈ tasks X nseg sid L) :
    t.coreL < coreH X t ∧ haloH X t ≤ X := by
  induction hd : X-L using Nat.strongRecOn generalizing sid L with
  | ind d ih =>
    rw [tasks] at hm
    split at hm
    · rename_i hg
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hm
      · have hp := task_progress X nseg sid L hg.2 hg.1
        constructor
        · change L < min X (rawH (makeTask X nseg sid L)); omega
        · exact Nat.min_le_left _ _
      · have hp := task_progress X nseg sid L hg.2 hg.1
        exact ih (X-rawH (makeTask X nseg sid L)) (by omega)
          (sid+1) (rawH (makeTask X nseg sid L)) hm rfl
    · contradiction

/-- GPU windows include their first prime; CPU half gaps omit the prime2. -/
def windowHalfGap (X : Nat) (t : Task) (i : Nat) : Nat :=
  ((windowPrimes X t)[i+1]!-(windowPrimes X t)[i]!)/2

def windowExtent (X : Nat) (t : Task) (K : Nat) : Nat :=
  min (coreIndexLength X t) ((windowPrimes X t).length-1-(K-1))

theorem window_row_agreement (X : Nat) (t : Task) (s i : Nat)
    (hL : t.coreL ≤ coreH X t) (hp : 1 ≤ primeCount t.coreL)
    (hi : i+s < (windowPrimes X t).length-1) :
    row (windowHalfGap X t) s i =
      row (halfGap (fun j => (primesBelow X)[j]!)) s (primeCount t.coreL-1+i) := by
  apply local_window_row _ _ (primeCount t.coreL-1) ((windowPrimes X t).length-1) s i
  · intro j hj
    exact window_pair_agreement X t j hL hp (by omega)
  · exact hi

theorem cpu_row_agreement (H X s i : Nat) (hHX : H ≤ X)
    (hi : i+s < primeCount H-2) :
    row (halfGap (fun j => (primesBelow H)[j]!)) s i =
      row (halfGap (fun j => (primesBelow X)[j]!)) s i := by
  apply row_locality
  intro j _ hj
  simp only [halfGap]
  rw [Gilbreath.CpuInitialization.prime_prefix_agreement H X (j+2) hHX (by omega),
    Gilbreath.CpuInitialization.prime_prefix_agreement H X (j+1) hHX (by omega)]

theorem lift_settlement (a : Nat → Nat) (len localK K : Nat)
    (hlocal : 1 ≤ localK) (hK : localK ≤ K)
    (hb : BinaryOn (row a (localK-1)) 0 (len-(localK-1))) :
    BinaryOn (row a (K-1)) 0 (len-(K-1)) := by
  have h := binary_propagation (row a (localK-1)) 0 (len-(localK-1))
    (K-localK) hb
  have he : localK-1+(K-localK)=K-1 := by omega
  have hl : len-(localK-1)-(K-localK)=len-(K-1) := by omega
  intro i hi hj
  have hb := h i hi (by omega)
  rw [← row_add,he] at hb
  exact hb

/-- The task loop supplies coverage. All local domains are clipped to the
actual finite prime triangle, including the final task without a halo. -/
theorem global_settlement (X nseg H K : Nat)
    (hn : 2 ≤ nseg) (hSH : S ≤ H) (hHX : H ≤ X) (hK : 1 ≤ K)
    (hcpuHalo : K ≤ primeCount H-primeCount S)
    (cpu : BinaryOn (row (halfGap (fun j => (primesBelow H)[j]!)) (K-1))
      0 (primeCount H-2-(K-1)))
    (halos : ∀ t ∈ tasks X nseg 0 S, coreH X t < X → K ≤ (haloPrimes X t).length)
    (windows : ∀ t ∈ tasks X nseg 0 S,
      BinaryOn (row (windowHalfGap X t) (K-1)) 0 (windowExtent X t K)) :
    BinaryOn (row (halfGap (fun j => (primesBelow X)[j]!)) (K-1))
      0 (primeCount X-2-(K-1)) := by
  have hs : 2 ≤ primeCount S := primesBelow_length_ge_two (by change 4 ≤ 1966080; omega)
  have hm := primeCount_mono S H hSH
  intro i _ hi
  obtain hc | ⟨t,ht,hlo,hhi⟩ := global_halfGap_coverage X nseg i hn (by omega) (by omega)
  · have hid : i+(K-1) < primeCount H-2 := by omega
    rw [← cpu_row_agreement H X (K-1) i hHX hid]
    exact cpu i (by omega) (by omega)
  · have htBounds := task_member_bounds X nseg 0 S t ht
    have hp : 1 ≤ primeCount t.coreL := by
      have hh := primeCount_mono S t.coreL (tasks_member_start X nseg 0 S t ht)
      omega
    let j := i-(primeCount t.coreL-1)
    have hij : primeCount t.coreL-1+j=i := by dsimp [j]; omega
    have hj : j < coreIndexLength X t := by dsimp [j]; omega
    have hcone : j+(K-1) < (windowPrimes X t).length-1 := by
      by_cases hf : coreH X t < X
      · have hh := halo_dependency_extent X t K (Nat.le_of_lt htBounds.1) hK (halos t ht hf)
        have hcore : coreIndexLength X t = (corePrimes X t).length := by
          simp only [coreIndexLength,hf,↓reduceIte]
        rw [hcore] at hj
        omega
      · have hbound : coreH X t ≤ X := Nat.min_le_left X (rawH t)
        have hx : coreH X t=X := by omega
        have hhalo : haloH X t=X := by
          have hh := endpoints_order X t
          omega
        have hc := interval_count t.coreL (haloH X t) (by omega)
        change primeCount t.coreL+(windowPrimes X t).length=primeCount (haloH X t) at hc
        rw [hhalo] at hc
        omega
    have hb := windows t ht j (by omega) (by unfold windowExtent; omega)
    have he := window_row_agreement X t (K-1) j (Nat.le_of_lt htBounds.1) hp hcone
    rw [hij] at he
    rwa [he] at hb

end Gilbreath.SourceGluing
