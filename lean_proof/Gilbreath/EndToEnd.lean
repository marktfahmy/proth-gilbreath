import Gilbreath.AlgorithmAssembly
import Gilbreath.SourceConfiguration

namespace Gilbreath
open Gilbreath.Trace Gilbreath.Problem

/-- The modeled sparse sweep, including prior sessions and interrupted durable
prefixes, has a verified reachable history whose initial journal is empty.
This is an input proof obligation; existing checkpoint bytes alone do not
establish it. Successful allocation and primitive execution are interpreted
according to the explicit source-model boundary in the audit report. -/
def ModeledExecution (X : Nat) (source : SourceConfiguration.SourceConfig)
    (trace : RunTrace) : Prop :=
  SourceConfiguration.Supported source ∧
    HostHistory.CompletedExecution X source.trace trace

/-- Observable, decidable certificate conditions. Execution provenance is the
separate ModeledExecution premise and is never inferred from these checks. -/
def Certificate (X : Nat) (source : SourceConfiguration.SourceConfig)
    (trace : RunTrace) : Bool := certificateCheck X source.trace trace

/-- Complete mathematical consequence of the modeled sparse execution and its
certificate. The model and source-refinement audit have separate mechanical
and external execution boundaries; no real checkpoint is certified by naming
this theorem. The prime-count equality is through X, the array intervals are
half-open, and K is the one-based half-gap row. -/
theorem gilbreath_algorithm_sound
    (X : Nat) (source : SourceConfiguration.SourceConfig) (trace : RunTrace)
    (execution : ModeledExecution X source trace)
    (certificate : Certificate X source trace=true) :
    (∀ r∈trace.records,
      CheckpointHistory.Produced ModeledProgram.Emit r ∧ AlgorithmAssembly.BuffersExact r) ∧
    trace.initial.corePrimes+(trace.records.map Record.corePrimes).sum=primeCount (X+1) ∧
    (∀ r∈trace.records,
      BinaryOn (row (CertificateAssembly.recordHalfGap r) (finalK trace-1)) 0
        (CertificateAssembly.recordExtent r (finalK trace))) ∧
    GilbreathBelow X := by
  have hs:=AlgorithmAssembly.modeled_execution_sound X source.trace trace execution.2 certificate
  have hp:=(HostHistory.completed_outputs X source.trace trace execution.2).2
  exact ⟨fun r hr=>⟨hp r hr,hs.1 r hr⟩,hs.2⟩

end Gilbreath
