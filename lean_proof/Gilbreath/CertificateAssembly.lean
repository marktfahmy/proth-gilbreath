import Gilbreath.InitialProgram
import Gilbreath.TraceChain

namespace Gilbreath.CertificateAssembly
open Gilbreath Gilbreath.Problem Gilbreath.Trace Gilbreath.HostCoverage Gilbreath.TraceChain

def recordHalfGap (r : Record) (j : Nat) : Nat :=
  ((primeInterval r.coreL r.haloH)[j+1]!-(primeInterval r.coreL r.haloH)[j]!)/2

def recordExtent (r : Record) (K : Nat) : Nat :=
  min r.corePrimes ((primeInterval r.coreL r.haloH).length-1-(K-1))

/-- Semantic invariant to be derived from source execution. This is deliberately
separate from the observable structural certificate and is never assumed from a log. -/
structure RecordSemantics (r : Record) : Prop where
  coreCount : r.corePrimes=(primeInterval r.coreL r.coreH).length
  haloCount : r.haloPrimes=(primeInterval r.coreH r.haloH).length
  positive : 1≤r.kWindow
  settled : ∀ K, r.kWindow≤K → K≤4096 →
    (r.coreH<r.haloH → K≤r.haloPrimes) →
    BinaryOn (row (recordHalfGap r) (K-1)) 0 (recordExtent r K)

theorem matched_counts (X : Nat) (t : Task) (r : Record)
    (hm : Matches X t r) (hs : RecordSemantics r) :
    r.corePrimes=(corePrimes X t).length ∧ r.haloPrimes=(haloPrimes X t).length := by
  constructor
  · simpa only [corePrimes,hm.2.1,hm.2.2.1] using hs.coreCount
  · simpa only [haloPrimes,hm.2.2.1,hm.2.2.2] using hs.haloCount

theorem matched_settlement (X : Nat) (t : Task) (r : Record) (K : Nat)
    (hm : Matches X t r) (hs : RecordSemantics r)
    (hK : r.kWindow≤K) (hmax : K≤4096)
    (hh : r.coreH<r.haloH → K≤r.haloPrimes) :
    BinaryOn (row (SourceGluing.windowHalfGap X t) (K-1)) 0 (SourceGluing.windowExtent X t K) := by
  have hb := hs.settled K hK hmax hh
  have he : recordHalfGap r=SourceGluing.windowHalfGap X t := by
    funext j
    simp only [recordHalfGap,SourceGluing.windowHalfGap,windowPrimes,hm.2.1,hm.2.2.2]
  rw [he] at hb
  have hc := (matched_counts X t r hm hs).1
  have hcore : coreIndexLength X t≤(corePrimes X t).length := by
    unfold coreIndexLength
    split <;> omega
  have hlen : SourceGluing.windowExtent X t K≤recordExtent r K := by
    unfold SourceGluing.windowExtent recordExtent
    rw [hc,hm.2.1,hm.2.2.2]
    change min (coreIndexLength X t) ((windowPrimes X t).length-1-(K-1))≤
      min (corePrimes X t).length ((windowPrimes X t).length-1-(K-1))
    omega
  intro j hj hk
  exact hb j hj (by omega)

theorem paired_counts (X : Nat) (ts : List Task) (rs : List Record)
    (hp : Pairs (Matches X) ts rs) (hs : ∀ r∈rs,RecordSemantics r) :
    (rs.map Record.corePrimes).sum=sumCoreCounts X ts := by
  induction hp with
  | nil => rfl
  | @cons t r ts rs hmatch hp ih =>
    have hr := (matched_counts X t r hmatch (hs r (by simp))).1
    have hi := ih (fun r hr=>hs r (List.mem_cons_of_mem _ hr))
    simp only [List.map_cons,List.sum_cons,sumCoreCounts,hr,hi]

theorem cpu_count_interval (U : Nat) (hu : 2≤U) :
    (primeInterval 2 U).length=primeCount U := by
  have hsmall : primeInterval 0 2=[] := by decide
  have he := primeInterval_split 0 2 U (by omega) hu
  rw [hsmall,List.nil_append,primeInterval_zero] at he
  rw [he]
  rfl

/-- All coverage and prime-index agreement are now derived. Only the separately
proved per-record invariant remains to be supplied by the operational model. -/
theorem accepted_execution_gilbreath (X : Nat) (c : Config) (trace : RunTrace)
    (a : InitialProgram.Inputs X) (hi : InitialProgram.Executes X a trace.initial)
    (hc : CertificateConditions X c trace)
    (hs : ∀ r∈trace.records,RecordSemantics r) : GilbreathBelow X := by
  have hpairs := certificate_task_pairs X c trace hc
  have hinitK := finalK_initial trace
  have hb := checked_global_obligations ((certificateCheck_iff X c trace).mpr hc)
  rcases hc with ⟨hconfig,hXlo,hXhi,_,_,_,_,_,_,_,_,hrecords,_⟩
  have hHX : InitialGapBounds.H≤X := by
    change 2*1966080<X at hXlo
    change 3932160≤X
    omega
  have hic := InitialProgram.executes_counts X a trace.initial hHX hXhi hi
  have hip := InitialProgram.executes_firstColumn X a trace.initial hHX hXhi hi
  have his := InitialProgram.executes_settlement X a trace.initial hHX hXhi hi
  rw [InitialProgram.length_count] at his
  have hpositive : 1≤finalK trace := Nat.le_trans his.1 hinitK
  have hcpu := SourceGluing.lift_settlement _ (primeCount InitialGapBounds.H-2)
    trace.initial.kWindow (finalK trace) his.1 hinitK his.2.2
  have hglobal := SourceGluing.global_settlement X c.nseg InitialGapBounds.H (finalK trace)
    hconfig.1 (by decide) hHX hpositive (by rw [←hic.2];exact hb.2.2.1) hcpu
    (by
      intro t ht hnonfinal
      obtain ⟨r,hr,hm⟩ := paired_record X _ _ hpairs t ht
      have hh : r.coreH<r.haloH := by
        rw [hm.2.2.1,hm.2.2.2]
        exact (TaskGeometry.generated_halo_positive X c.nseg t ht).mpr hnonfinal
      have hcount := (matched_counts X t r hm (hs r hr)).2
      rw [←hcount]
      exact (hrecords r hr).2 hh)
    (by
      intro t ht
      obtain ⟨r,hr,hm⟩ := paired_record X _ _ hpairs t ht
      exact matched_settlement X t r (finalK trace) hm (hs r hr)
        (finalK_record trace r hr) hb.1 (hrecords r hr).2)
  exact gilbreathBelow_of_settlement X (finalK trace) (by change 2*1966080<X at hXlo;omega)
    hpositive hb.1 (fun k hk hkm _=>hip k hk hkm) hglobal

theorem accepted_execution_prime_count (X : Nat) (c : Config) (trace : RunTrace)
    (a : InitialProgram.Inputs X) (hi : InitialProgram.Executes X a trace.initial)
    (hc : CertificateConditions X c trace)
    (hs : ∀ r∈trace.records,RecordSemantics r) :
    trace.initial.corePrimes+(trace.records.map Record.corePrimes).sum=primeCount X := by
  have hpairs := certificate_task_pairs X c trace hc
  rcases hc with ⟨hconfig,hXlo,hXhi,_,_,_,_,_,_,_,_,_,_⟩
  have hHX : InitialGapBounds.H≤X := by
    change 2*1966080<X at hXlo
    change 3932160≤X
    omega
  have hic := InitialProgram.executes_counts X a trace.initial hHX hXhi hi
  rw [hic.1,paired_counts X _ _ hpairs hs]
  have hcount := source_prime_count_exact X c.nseg hconfig.1 (by change 2*1966080<X at hXlo;change 1966080≤X;omega)
  rw [cpu_count_interval S (by decide)] at hcount
  exact hcount

end Gilbreath.CertificateAssembly
