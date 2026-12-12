import Gilbreath.HostHistory
import Gilbreath.CertificateAssembly
import Gilbreath.ImplementationSafety

namespace Gilbreath.AlgorithmAssembly
open Gilbreath Gilbreath.Problem Gilbreath.Trace Gilbreath.HostCoverage
open Gilbreath.CheckpointHistory Gilbreath.CertificateAssembly

/-- Actual compacted buffers in every producing execution. -/
def BuffersExact (r : Record) : Prop :=
  ∀ X c t (ev : ModeledProgram.PhysicalEvents X) diagnosticG,
    ConfigValid c → X≤10^18 → t∈tasks X c.nseg 0 S →
    ModeledProgram.PhysicalCompleted X c t ev →
    r=ModeledProgram.project X t (ModeledProgram.physicalSuper X c t ev) diagnosticG →
    (ModeledProgram.physicalSuper X c t ev).phase1.primeList=primeInterval r.coreL r.haloH ∧
    (ModeledProgram.physicalSuper X c t ev).phase1.flatGaps=
      Extraction.halfGaps (primeInterval r.coreL r.haloH) ∧
    ImplementationSafety.PhysicalSafe X c t ev

theorem successful_buffers_exact (r : Record) (ho : r.overflow=0) : BuffersExact r := by
  intro X c t ev diagnosticG hc hX ht hd hr
  subst r
  have hoff : (ModeledProgram.physicalSuper X c t ev).overflow=0#32 := ModeledProgram.word_zero _ ho
  have hi := ModeledProgram.derived_inputs X c t ev.model hc hX ht
  rw [ModeledProgram.physicalSuper_eq X c t ev hi hd.1] at hoff ⊢
  have hs := SuperSegment.runSuper_exact (ModeledProgram.generatedBase X ev.model)
    (BaseInitialization.baseLimit X ev.model.outer+1) (t.coreL/30) t.coreSegs t.haloSegs X
    (ModeledProgram.configs X c t ev.model) (ModeledProgram.effectiveS0 c t) c.maxSteps
    ev.model.denseOther ev.model.sparseStale (ModeledProgram.queueOrder X c t ev.model) 160000 hi hoff
  have ha := TaskGeometry.generated_alignment X c.nseg 0 S t (by decide) ht
  have hstart := TaskGeometry.byte_start t ha
  have hhalo := TaskGeometry.window_endpoint X t ha
  refine ⟨?_,?_,ImplementationSafety.physical_safe X c t ev hc hX ht hd⟩
  · have hp := hs.1
    rw [hstart,hhalo] at hp
    exact hp
  · have hg := hs.2.1
    rw [hstart,hhalo] at hg
    exact hg

/-- Conditional assembly from the physical source-operation model. The final
source audit and external primitive contracts are documented separately. -/
theorem modeled_execution_sound (X : Nat) (c : Config) (trace : RunTrace)
    (execution : HostHistory.CompletedExecution X c trace)
    (certificate : certificateCheck X c trace=true) :
    (∀ r∈trace.records,BuffersExact r) ∧
    trace.initial.corePrimes+(trace.records.map Record.corePrimes).sum=primeCount (X+1) ∧
    (∀ r∈trace.records,
      BinaryOn (row (recordHalfGap r) (finalK trace-1)) 0 (recordExtent r (finalK trace))) ∧
    GilbreathBelow X := by
  obtain ⟨⟨a,hi⟩,produced⟩ := HostHistory.completed_outputs X c trace execution
  have hc := (certificateCheck_iff X c trace).mp certificate
  have hrecords := hc.2.2.2.2.2.2.2.2.2.2.2.1
  have hs : ∀r∈trace.records,RecordSemantics r := by
    intro r hr
    obtain ⟨Y,d,t,_,_,he⟩ := produced r hr
    exact ModeledProgram.emit_recordSemantics Y d t r he (hrecords r hr).1.1 (hrecords r hr).1.2.1
  have hg := accepted_execution_gilbreath X c trace a hi hc hs
  have hcount := accepted_execution_prime_count X c trace a hi hc hs
  have hglobals := checked_global_obligations certificate
  rcases hc with ⟨_,hXlo,_,hXe,_,_,_,_,_,_,_,_,_⟩
  refine ⟨?_,?_,?_,hg⟩
  · intro r hr
    exact successful_buffers_exact r (hrecords r hr).1.2.1
  · rw [even_endpoint_count (by change 2*1966080<X at hXlo;omega) hXe]
    exact hcount
  · intro r hr
    exact (hs r hr).settled (finalK trace) (TraceChain.finalK_record trace r hr)
      hglobals.1 (hrecords r hr).2

end Gilbreath.AlgorithmAssembly
