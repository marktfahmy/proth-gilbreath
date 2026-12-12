import Gilbreath.CheckpointHistory
import Gilbreath.CertificateAssembly

namespace Gilbreath.RunHistory
open Gilbreath.Trace Gilbreath.HostCoverage Gilbreath.CheckpointHistory Gilbreath.CertificateAssembly

/-- A final observable record list is drawn only from source-accepted complete
journal entries with a checked history starting empty. This explicitly covers
records retained across any number of restarts and earlier target limits. -/
def VerifiedTrace (execute : Nat → Config → Task → Record → Prop)
    (X : Nat) (c : Config) (trace : RunTrace) : Prop :=
  ∃ journal : List Record, JournalFromEmpty execute journal ∧
    ∀ r∈trace.records,r∈load X c.nseg journal

theorem verified_records_semantic
    (execute : Nat → Config → Task → Record → Prop)
    (sourceSound : ∀ X c t r, ConfigValid c → t∈tasks X c.nseg 0 S →
      execute X c t r → r.unresolved=0 → r.overflow=0 → RecordSemantics r)
    (X : Nat) (c : Config) (trace : RunTrace)
    (history : VerifiedTrace execute X c trace)
    (hc : CertificateConditions X c trace) :
    ∀ r∈trace.records,RecordSemantics r := by
  obtain ⟨journal,hjournal,hobserved⟩ := history
  have hp := history_preserves
    (fun r => r.unresolved=0 → r.overflow=0 → RecordSemantics r)
    sourceSound X c.nseg journal hjournal
  rcases hc with ⟨_,_,_,_,_,_,_,_,_,_,_,hrecords,_⟩
  intro r hr
  have hs := hp r (hobserved r hr)
  exact hs (hrecords r hr).1.1 (hrecords r hr).1.2.1

/-- Abstract composition for a concrete source relation to instantiate. Its
sourceSound premise remains visible until that source relation is supplied. -/
theorem verified_history_gilbreath
    (execute : Nat → Config → Task → Record → Prop)
    (sourceSound : ∀ X c t r, ConfigValid c → t∈tasks X c.nseg 0 S →
      execute X c t r → r.unresolved=0 → r.overflow=0 → RecordSemantics r)
    (X : Nat) (c : Config) (trace : RunTrace)
    (history : VerifiedTrace execute X c trace)
    (a : Gilbreath.InitialProgram.Inputs X)
    (initial : Gilbreath.InitialProgram.Executes X a trace.initial)
    (hc : CertificateConditions X c trace) :
    Gilbreath.Problem.GilbreathBelow X ∧
      trace.initial.corePrimes+(trace.records.map Record.corePrimes).sum=Gilbreath.Problem.primeCount X := by
  have hs := verified_records_semantic execute sourceSound X c trace history hc
  exact ⟨accepted_execution_gilbreath X c trace a initial hc hs,
    accepted_execution_prime_count X c trace a initial hc hs⟩

end Gilbreath.RunHistory
