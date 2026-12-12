import Gilbreath.CpuExecution
import Gilbreath.CpuInterval
import Gilbreath.InitialGapBounds
import Gilbreath.HostCoverage

namespace Gilbreath.CpuInitialization
open Gilbreath Gilbreath.Problem

/-- Literal main.cu loop i=1; i+1<size; ++i, including bounded-word casts. -/
def initialHalfGaps (ps:List Nat) : List Nat :=
  (List.range (ps.length-2)).map (fun i=>
    (Gilbreath.InitialGapBounds.sourceHalfGap ps[i+1]! ps[i+2]!).toNat)

theorem initialHalfGaps_length (ps:List Nat) : (initialHalfGaps ps).length=ps.length-2 := by
  simp [initialHalfGaps]

theorem initialHalfGaps_entry (ps:List Nat) (i:Nat) (hi:i<ps.length-2) :
    (initialHalfGaps ps)[i]! =
      (Gilbreath.InitialGapBounds.sourceHalfGap ps[i+1]! ps[i+2]!).toNat := by
  rw [getElem!_pos (initialHalfGaps ps) i (by rw [initialHalfGaps_length];exact hi)]
  simp [initialHalfGaps]

theorem source_initialHalfGaps_exact (i:Nat)
    (hi:i<(primesBelow Gilbreath.InitialGapBounds.H).length-2) :
    (initialHalfGaps (primesBelow Gilbreath.InitialGapBounds.H))[i]! =
      halfGap (fun j=>(primesBelow Gilbreath.InitialGapBounds.H)[j]!) i := by
  rw [initialHalfGaps_entry _ i hi,
    Gilbreath.InitialGapBounds.source_initial_cast_exact (i+1) (by omega)]
  rfl

def initialFirstCheck : Bool :=
  Gilbreath.Cpu.verifyFirstColumn (primesBelow Gilbreath.InitialGapBounds.H) 4096

def initialSettlement : Option Nat :=
  Gilbreath.Cpu.denseSettlement (initialHalfGaps (primesBelow Gilbreath.InitialGapBounds.H)) 4096

theorem settlement_of_agreement (input : List Nat) (a : Nat → Nat) (len steps K : Nat)
    (hl : input.length = len)
    (ha : ∀ j, j < len → input[j]! = a j)
    (h : Gilbreath.Cpu.denseSettlement input steps = some K) :
    1 ≤ K ∧ K ≤ steps+1 ∧ BinaryOn (row a (K-1)) 0 (len-(K-1)) := by
  have hc := Gilbreath.Cpu.denseSettlement_sound input steps K h
  refine ⟨hc.1,hc.2.1,?_⟩
  intro i hi hj
  have hb := hc.2.2 i hi (by omega)
  have he : row (fun j => input[j]!) (K-1) i = row a (K-1) i := by
    apply row_locality
    intro j _ hju
    exact ha j (by omega)
  rwa [he] at hb

theorem initialSettlement_sound (K:Nat)
    (h:Gilbreath.Cpu.denseSettlement
      (initialHalfGaps (primesBelow Gilbreath.InitialGapBounds.H)) 4096=some K) :
    1≤K ∧ K≤4097 ∧ BinaryOn
      (row (halfGap (fun j=>(primesBelow Gilbreath.InitialGapBounds.H)[j]!)) (K-1)) 0
      ((primesBelow Gilbreath.InitialGapBounds.H).length-2-(K-1)) :=
  settlement_of_agreement _ _ _ 4096 K
    (initialHalfGaps_length _) source_initialHalfGaps_exact h

theorem prime_prefix_agreement (H X j:Nat) (hHX:H≤X) (hj:j<primeCount H) :
    (primesBelow X)[j]! =(primesBelow H)[j]! := by
  have he:=Gilbreath.HostCoverage.interval_global_index 0 H X j (by omega) hHX
    (by simpa only [Gilbreath.HostCoverage.primeInterval_zero,primeCount] using hj)
  have hz:primeCount 0=0 := rfl
  simpa only [hz,Nat.zero_add,Gilbreath.HostCoverage.primeInterval_zero] using he

theorem initialFirstCheck_global (X:Nat) (hHX:Gilbreath.InitialGapBounds.H≤X)
    (h:Gilbreath.Cpu.verifyFirstColumn (primesBelow Gilbreath.InitialGapBounds.H) 4096=true) :
    ∀k,1≤k → k≤4096 → row (fun j=>(primesBelow X)[j]!) k 0=1 := by
  have hs:4096+1≤(primesBelow Gilbreath.InitialGapBounds.H).length := by
    unfold Gilbreath.Cpu.verifyFirstColumn at h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1.1.1
  have hc:=Gilbreath.Cpu.verifyFirstColumn_sound (primesBelow Gilbreath.InitialGapBounds.H) 4096 h
  intro k hk hkm
  have he:row (fun j=>(primesBelow X)[j]!) k 0=
      row (fun j=>(primesBelow Gilbreath.InitialGapBounds.H)[j]!) k 0 := by
    apply row_locality
    intro j _ hj
    exact prime_prefix_agreement _ X j hHX (by unfold primeCount;omega)
  rw [he]
  exact hc k hk hkm

end Gilbreath.CpuInitialization
