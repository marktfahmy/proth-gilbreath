import Gilbreath.RuntimeCounters
import Gilbreath.AllocationBounds
import Gilbreath.HostCounter

namespace Gilbreath.ImplementationSafety
open Gilbreath Gilbreath.Trace Gilbreath.HostCoverage Gilbreath.ModeledProgram
open Gilbreath.Phase1Host Gilbreath.AllocationBounds

/-- Concrete destination counters/reset/retries and allocation sizes for the
physical execution. These are derived properties, not extra output premises. -/
def PhysicalSafe (X : Nat) (c : Config) (t : Task) (ev : PhysicalEvents X) : Prop :=
  RuntimeCounters.OperationalSafe X c t ev ∧
  let p:=physicalPhase1 X c t ev
  let flat:=ensureFlatCapacity (p.primeList.length-1+16) (initialFlatCapacity c.nseg)
  p.primeList.length≤2^32 ∧ p.gapCapacity<2^32 ∧ c.nseg*p.gapCapacity*2<2^64 ∧
  flat≤maxFlatCapacity ∧ flat*2<2^64 ∧ phase2Capacity flat<2^32 ∧ phase2Capacity flat*16<2^64

theorem physical_safe (X : Nat) (c : Config) (t : Task) (ev : PhysicalEvents X)
    (hc : ConfigValid c) (hX : X≤10^18) (ht : t∈tasks X c.nseg 0 S)
    (hd : PhysicalCompleted X c t ev) : PhysicalSafe X c t ev := by
  have hi:=derived_inputs X c t ev.model hc hX ht
  refine ⟨RuntimeCounters.physical_completed_safe X c t ev hc hX ht hd,?_⟩
  dsimp only
  rw [physicalPhase1_eq X c t ev hi hd.1]
  have ha:=phase1_allocations (generatedBase X ev.model)
    (BaseInitialization.baseLimit X ev.model.outer+1) (t.coreL/30) t.coreSegs t.haloSegs X
    c.nseg (configs X c t ev.model) 160000 hi hc.2.1 (generated_count X c t hc ht)
    (by decide) (fun _ _=>hc.2.2.2.2.2.2.1) (fun _ _=>by change (524288 : Nat)<2^32; decide)
  exact ⟨ha.1,ha.2.1,ha.2.2.1,ha.2.2.2.1,ha.2.2.2.2.1,ha.2.2.2.2.2.1,ha.2.2.2.2.2.2.1⟩

end Gilbreath.ImplementationSafety
