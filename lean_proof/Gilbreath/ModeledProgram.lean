import Gilbreath.SuperSegment
import Gilbreath.TaskGeometry
import Gilbreath.WorkDistribution
import Gilbreath.Phase2Queue
import Gilbreath.CertificateAssembly
import Gilbreath.ScatterProjection
import Gilbreath.FineScatterExecution
import Gilbreath.DiagnosticFields
import Gilbreath.GapDigest

set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000

namespace Gilbreath.ModeledProgram
open Gilbreath Gilbreath.Problem Gilbreath.Trace Gilbreath.HostCoverage
open Gilbreath.BaseInitialization Gilbreath.Phase1Host Gilbreath.GpuSieveExecution
open Gilbreath.WorkDistribution Gilbreath.Phase1.Buckets

theorem insertHit_comm (mem : Gilbreath.SieveMemory.Memory) (a b : Nat) :
    Gilbreath.SieveMemory.insertHit (Gilbreath.SieveMemory.insertHit mem a) b=
      Gilbreath.SieveMemory.insertHit (Gilbreath.SieveMemory.insertHit mem b) a := by
  funext w
  unfold Gilbreath.SieveMemory.insertHit
  by_cases ha : w=Gilbreath.Phase1.hitWord a <;>
    by_cases hb : w=Gilbreath.Phase1.hitWord b <;>
      by_cases hab : Gilbreath.Phase1.hitWord a=Gilbreath.Phase1.hitWord b <;>
        simp only [ha,hb,hab,eq_comm,ite_true,ite_false]
  all_goals first | omega | (apply BitVec.eq_of_getLsbD_eq; intro i; simp [BitVec.getLsbD_or,Bool.or_comm,Bool.or_left_comm])

theorem writeHits_perm_memory (as bs : List Nat) (hp : as.Perm bs)
    (mem : Gilbreath.SieveMemory.Memory) :
    Gilbreath.SieveMemory.writeHits as mem=Gilbreath.SieveMemory.writeHits bs mem := by
  induction hp generalizing mem with
  | nil => rfl
  | cons a hp ih => exact ih _
  | swap a b rest =>
    simp only [Gilbreath.SieveMemory.writeHits,insertHit_comm mem a b]
  | trans h1 h2 ih1 ih2 => exact (ih1 mem).trans (ih2 mem)

/-- Actual local transported bucket hits feed the same padded initialization,
clipping loop and bit extraction as the kernel. -/
def extractTransported (cfg : GpuSieveExecution.Config) (ps : List Nat)
    (base limit : Nat) (localBuckets : List Nat) : List Nat :=
  let marked:=Gilbreath.SieveMemory.writeHits
    ((directHits cfg ps base).map (fun h=>h-8*base) ++ localBuckets)
    (Gilbreath.SieveMemory.initialMemory base (fun _=>0))
  let clipped:=(List.range 256).foldl (fun mem tid=>Gilbreath.SieveMemory.threadClip base limit tid mem) marked
  Gilbreath.Extraction.flatten (Gilbreath.Extraction.sourceSegmentLists (30*base)
    (fun tid word=>clipped (65*tid+word)))

theorem extractTransported_eq (cfg : GpuSieveExecution.Config) (ps : List Nat)
    (base limit : Nat) (localBuckets : List Nat)
    (hp : localBuckets.Perm ((bucketResult cfg).written.map (fun h=>h-8*base))) :
    extractTransported cfg ps base limit localBuckets=sourceSegment ps base limit cfg := by
  have hm := writeHits_perm_memory _ _ (List.Perm.append_left ((directHits cfg ps base).map (fun h=>h-8*base)) hp)
    (Gilbreath.SieveMemory.initialMemory base (fun _=>0))
  unfold extractTransported sourceSegment clippedMemory markedMemory
  simp only [emittedHits,List.map_append]
  rw [hm]

def assemblePhase1 (chunks : List (List Nat)) (core halo : Nat) : Phase1Host.Result :=
  let metadata:=Gilbreath.Phase1Host.scanCounts core 0 0 0 0 chunks
  ⟨chunks,Gilbreath.Extraction.flatten chunks,checkedStored chunks,metadata,metadata.core,metadata.halo,
    Gilbreath.Extraction.coreGapCount (decide (0<halo)) metadata.core metadata.halo,
    chunkFlags chunks,retryCapacity (maximumCount chunks) 4096 160000 (by decide)⟩

theorem assemblePhase1_eq (ps : List Nat) (base core halo limit : Nat)
    (cfg : Nat → GpuSieveExecution.Config) :
    assemblePhase1 (rawSegments (activeBase ps (windowH base (core+halo) limit)) base (core+halo)
      (windowH base (core+halo) limit) (fun i=>preparedConfig (cfg i))) core halo=
      runPhase1 ps base core halo limit cfg := rfl

def runWithPhase1 (p1 : Phase1Host.Result) (halo eff maxSteps : Nat)
    (denseOther : Nat → Nat → Nat) (stale : Nat → Nat → Nat → Nat) (order : List Nat) : SuperSegment.Result :=
  let total:=p1.metadata.total-1
  let p2:=Phase2Host.runPhase2 (SuperSegment.input p1) total p1.coreGaps (decide (0<halo)) eff maxSteps denseOther stale order
  ⟨p1,p2,total,p1.coreGaps,(Phase2Host.flagWord p1.flags)|||p2.overflow,p2.unresolved⟩

theorem runWithPhase1_eq (ps : List Nat) (base core halo limit : Nat)
    (cfg : Nat → GpuSieveExecution.Config) (eff maxSteps : Nat)
    (denseOther : Nat → Nat → Nat) (stale : Nat → Nat → Nat → Nat) (order : List Nat) :
    runWithPhase1 (runPhase1 ps base core halo limit cfg) halo eff maxSteps denseOther stale order=
      SuperSegment.runSuper ps base core halo limit cfg eff maxSteps denseOther stale order := rfl

theorem flatMap_perm_congr (xs : List α) (f g : α → List β)
    (h : ∀x∈xs,(f x).Perm (g x)) : (xs.flatMap f).Perm (xs.flatMap g) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    exact (h x (by simp)).append (ih (by intro y hy;exact h y (by simp [hy])))

def canonicalLocal (cfg : GpuSieveExecution.Config) (ps : List Nat) (base : Nat) : List Nat :=
  (bucketEntries cfg ps).flatMap (fun e=>(Gilbreath.Phase1.intervalTrace e.pq e.pc.val base (endByte base)).map
    (fun h=>h-8*base))

theorem canonicalLocal_cutoff (a b : GpuSieveExecution.Config) (ps : List Nat) (base : Nat)
    (h : a.pcut=b.pcut) : canonicalLocal a ps base=canonicalLocal b ps base := by
  unfold canonicalLocal bucketEntries
  rw [h]

theorem bucketLocal_canonical (cfg : GpuSieveExecution.Config) (ps : List Nat) (base : Nat)
    (hvalid : ∀e∈bucketEntries cfg ps,71≤e.value ∧ e.value≤1000004096)
    (hbase : 30*base≤1000000020000000000)
    (hsplit : ∀e∈bucketEntries cfg ps,base≤cfg.splitByte e.value ∧ cfg.splitByte e.value≤endByte base)
    (hsplitBound : ∀e∈bucketEntries cfg ps,30*cfg.splitByte e.value≤1000000020000000000)
    (hs : ValidSchedule cfg ps base) (ho : (bucketResult cfg).overflow=false) :
    ((bucketResult cfg).written.map (fun h=>h-8*base)).Perm (canonicalLocal cfg ps base) := by
  have hb : (bucketResult cfg).written.Perm (bucketPrograms cfg ps base).flatten :=
    (buffer_pipeline_exact cfg.bufferCap cfg.bucketCap cfg.rounds cfg.reservationOrder hs.2 ho).trans hs.1.conserves
  apply (hb.map (fun h=>h-8*base)).trans
  unfold GpuSieveExecution.bucketPrograms canonicalLocal
  rw [List.map_flatten,List.map_map]
  change ((bucketEntries cfg ps).flatMap (fun e=>(tier3Program cfg e base).map (fun h=>h-8*base))).Perm _
  apply flatMap_perm_congr
  intro e he
  unfold tier3Program
  split
  · exact (Gilbreath.Phase1.cyclicTrace_perm e.pq e.pc base (cfg.splitByte e.value) (endByte base)
      (hvalid e he).1 (hvalid e he).2 hbase (hsplitBound e he) (hsplit e he).1 (hsplit e he).2).map _
  · exact List.Perm.refl _

/-- Total canonical comparison config, not an input execution schedule. -/
def seedConfig (c : Trace.Config) (base : Nat) : GpuSieveExecution.Config :=
  ⟨c.ppriv,c.pcut,c.pmed,(fun _=>base),524288,(if c.nseg≤4096 then 176 else 88),[],[]⟩

/-- All non-determinism is operational data or primitive IEEE contracts.
No exact source outputs or binary-settlement assertions are stored here. -/
structure Events (X : Nat) where
  outer : SqrtCall (X-1)
  inner : SqrtCall (baseLimit X outer)
  denseOther : Nat → Nat → Nat
  sparseStale : Nat → Nat → Nat → Nat
  queueSteps : List Nat
  queueStale : Nat → Nat

def generatedBase (X : Nat) (ev : Events X) : List Nat := basePrimes X ev.outer ev.inner

def activePrimes (X : Nat) (t : Task) (ev : Events X) : List Nat :=
  activeBase (generatedBase X ev) (windowH (t.coreL/30) (t.coreSegs+t.haloSegs) X)

def configs (X : Nat) (c : Trace.Config) (t : Task) (ev : Events X) (i : Nat) : GpuSieveExecution.Config :=
  let base:=segmentByte (t.coreL/30) i
  Gilbreath.GpuSieveExecution.serialConfig (seedConfig c base) (activePrimes X t ev) base

def effectiveS0 (c : Trace.Config) (t : Task) : Nat := if t.coreL<100000000000 then 256 else c.screenSteps

def phase1 (X : Nat) (c : Trace.Config) (t : Task) (ev : Events X) : Phase1Host.Result :=
  runPhase1 (generatedBase X ev) (t.coreL/30) t.coreSegs t.haloSegs X (configs X c t ev)

def queueNeedFor (X : Nat) (c : Trace.Config) (t : Task) (ev : Events X) : Nat → Bool :=
  let p1:=phase1 X c t ev
  Phase2Execution.queueNeed (Phase2Host.screenFlags (SuperSegment.input p1) (p1.metadata.total-1) (effectiveS0 c t))
    (Phase2Host.totalBlocks (p1.metadata.total-1))

def queueState (X : Nat) (c : Trace.Config) (t : Task) (ev : Events X) : Phase2Queue.State :=
  let p1:=phase1 X c t ev
  let blocks:=Phase2Host.coreBlocks (p1.metadata.total-1) p1.coreGaps (decide (0<t.haloSegs))
  Phase2Queue.run blocks (queueNeedFor X c t ev) ev.queueSteps (Phase2Queue.fresh ev.queueStale)

def queueOrder (X : Nat) (c : Trace.Config) (t : Task) (ev : Events X) : List Nat := Phase2Queue.output (queueState X c t ev)

def Completed (X : Nat) (c : Trace.Config) (t : Task) (ev : Events X) : Prop :=
  Phase2Queue.Completed
    (Phase2Host.coreBlocks ((phase1 X c t ev).metadata.total-1) (phase1 X c t ev).coreGaps (decide (0<t.haloSegs)))
    (queueState X c t ev)

def superResult (X : Nat) (c : Trace.Config) (t : Task) (ev : Events X) : SuperSegment.Result :=
  SuperSegment.runSuper (generatedBase X ev) (t.coreL/30) t.coreSegs t.haloSegs X (configs X c t ev)
    (effectiveS0 c t) c.maxSteps ev.denseOther ev.sparseStale (queueOrder X c t ev)

/-- Every typed record field is computed. G is the source diagnostic, not a
claim that it equals the minimal mathematical settlement depth. -/
def project (X : Nat) (t : Task) (result : SuperSegment.Result) (diagnosticG : Nat) : Trace.Record :=
  {
    sid := t.sid
    coreL := t.coreL
    coreH := HostCoverage.coreH X t
    haloH := HostCoverage.haloH X t
    corePrimes := result.phase1.corePrimes
    haloPrimes := result.phase1.haloPrimes
    firstP := (Gilbreath.Extraction.flatten (result.phase1.segments.take t.coreSegs)).headD 0
    firstSegLastP := (Gilbreath.Extraction.lastAfter none (result.phase1.segments.headD [])).getD 0
    firstSegCount := (result.phase1.segments.headD []).length
    coreLastP := (Gilbreath.Extraction.lastAfter none
      (Gilbreath.Extraction.flatten (result.phase1.segments.take t.coreSegs))).getD 0
    haloFirstP := (Gilbreath.Extraction.flatten (result.phase1.segments.drop t.coreSegs)).headD 0
    haloLastP := (Gilbreath.Extraction.lastAfter none
      (Gilbreath.Extraction.flatten (result.phase1.segments.drop t.coreSegs))).getD 0
    maxGap := 2*(result.phase1.flatGaps.foldl max 0)
    coreMaxK := diagnosticG
    gapDigest := Gilbreath.GapDigest.buffer result.phase1.flatGaps result.phase1.coreGaps
    kWindow := result.phase2.K
    unresolved := result.unresolved.toNat
    overflow := result.overflow.toNat}


theorem derived_inputs (X : Nat) (c : Trace.Config) (t : Task) (ev : Events X)
    (hc : Trace.ConfigValid c) (hX : X≤10^18) (ht : t∈tasks X c.nseg 0 S)
    :
    Inputs (generatedBase X ev) (baseLimit X ev.outer+1) (t.coreL/30) t.coreSegs t.haloSegs X (configs X c t ev) := by
  rcases hc with ⟨hn,hN,hpriv,hcut,hmed,hPmed,hCutProd,hMedProd,hScreen,hMax,hGpus⟩
  refine ⟨basePrimes_exact X ev.outer ev.inner hX,
    TaskGeometry.generated_root_coverage X c.nseg t ev.outer ht,
    TaskGeometry.generated_geometry X c.nseg t hX ht,?_,?_,?_⟩
  · intro i hi
    exact ⟨hpriv,hcut,hmed⟩
  · intro i hi e he
    change segmentByte (t.coreL/30) i≤segmentByte (t.coreL/30) i ∧
      segmentByte (t.coreL/30) i≤endByte (segmentByte (t.coreL/30) i)
    unfold endByte
    omega
  · intro i hi
    exact Gilbreath.GpuSieveExecution.serialConfig_valid _ _ _

theorem activePrimes_valid (X : Nat) (c : Trace.Config) (t : Task) (ev : Events X)
    (hi : Inputs (generatedBase X ev) (baseLimit X ev.outer+1) (t.coreL/30)
      t.coreSegs t.haloSegs X (configs X c t ev)) :
    ∀p∈activePrimes X t ev,Prime p ∧ p≤1000004096 := by
  have he := activeBase_exact _ _ _ hi.baseExact hi.rootCovered
  have hH : windowH (t.coreL/30) (t.coreSegs+t.haloSegs) X≤1000000020000000000 :=
    Nat.le_trans (Nat.min_le_right _ _) hi.geometry.endBound
  have hm := activeRoot_max _ hH
  intro p hp
  change p∈activeBase _ _ at hp
  rw [he] at hp
  have hh := (mem_primesBelow _ p).mp hp
  exact ⟨hh.2,by omega⟩

theorem productionEntries_valid (X : Nat) (c : Trace.Config) (t : Task) (ev : Events X)
    (hi : Inputs (generatedBase X ev) (baseLimit X ev.outer+1) (t.coreL/30)
      t.coreSegs t.haloSegs X (configs X c t ev)) :
    ∀e∈bucketEntries (seedConfig c (t.coreL/30)) (activePrimes X t ev),
      71≤e.value ∧ e.value≤1000004096 := by
  intro e he
  exact largeEntries_valid _ (activePrimes_valid X c t ev hi) e (List.mem_filter.mp he).1

theorem production_bucketLocal (X : Nat) (c : Trace.Config) (t : Task) (ev : Events X)
    (hi : Inputs (generatedBase X ev) (baseLimit X ev.outer+1) (t.coreL/30)
      t.coreSegs t.haloSegs X (configs X c t ev)) (i : Nat) (hidx : i<t.coreSegs+t.haloSegs) :
    ((bucketResult (preparedConfig (configs X c t ev i))).written.map
      (fun h=>h-8*segmentByte (t.coreL/30) i)).Perm
      (canonicalLocal (seedConfig c (segmentByte (t.coreL/30) i)) (activePrimes X t ev)
        (segmentByte (t.coreL/30) i)) := by
  rw [←canonicalLocal_cutoff (preparedConfig (configs X c t ev i))
    (seedConfig c (segmentByte (t.coreL/30) i)) (activePrimes X t ev)
    (segmentByte (t.coreL/30) i) rfl]
  have hv := largeEntries_valid (activePrimes X t ev) (activePrimes_valid X c t ev hi)
  have hg := segment_geometry _ _ _ i hi.geometry hidx
  apply bucketLocal_canonical (preparedConfig (configs X c t ev i)) (activePrimes X t ev)
    (segmentByte (t.coreL/30) i)
  · intro e he
    exact hv e (List.mem_filter.mp he).1
  · omega
  · intro e he
    exact hi.split i hidx e (List.mem_filter.mp he).1
  · intro e he
    have hs := hi.split i hidx e (List.mem_filter.mp he).1
    unfold endByte at hs
    exact Nat.le_trans (Nat.mul_le_mul_left 30 hs.2) hg.2.2
  · exact preparedConfig_schedule _ _ _ (hi.schedule i hidx)
  · exact preparedConfig_success _

def sourceFineCount (c : Trace.Config) : Nat := if c.nseg≤4096 then 64 else 128

def sourceEntries (X : Nat) (c : Trace.Config) (t : Task) (ev : Events X) : List Gilbreath.Phase1.Buckets.PrimeProgram :=
  bucketEntries (seedConfig c (t.coreL/30)) (activePrimes X t ev)

def wholeSourcePrograms (X : Nat) (c : Trace.Config) (t : Task) (ev : Events X) : List (List Nat) :=
  let es:=sourceEntries X c t ev
  Gilbreath.ScatterProjection.wholePrograms es.length (fun i=>es[i.val]) (seedConfig c (t.coreL/30))
    (t.coreL/30) (t.coreSegs+t.haloSegs) (sourceFineCount c)

theorem completed_source_projection (X : Nat) (c : Trace.Config) (t : Task) (ev : Events X)
    (hi : Inputs (generatedBase X ev) (baseLimit X ev.outer+1) (t.coreL/30)
      t.coreSegs t.haloSegs X (configs X c t ev))
    (controls : Gilbreath.ScatterProjection.FixedBufferControls)
    (hd : controls.Completed (wholeSourcePrograms X c t ev)) (i : Nat) (hidx : i<t.coreSegs+t.haloSegs) :
    ((controls.output (wholeSourcePrograms X c t ev)).written.filterMap
      (Gilbreath.ScatterProjection.segmentProjection (segmentByte (t.coreL/30) i)
        (segmentByte (t.coreL/30) i+65536))).Perm
      (canonicalLocal (seedConfig c (segmentByte (t.coreL/30) i)) (activePrimes X t ev)
        (segmentByte (t.coreL/30) i)) := by
  let es:=sourceEntries X c t ev
  have hv : ∀j : Fin es.length,71≤es[j.val].value ∧ es[j.val].value≤1000004096 := by
    intro j
    exact productionEntries_valid X c t ev hi _ (List.getElem_mem j.isLt)
  have hp := Gilbreath.ScatterProjection.completed_whole_projection es.length (fun j=>es[j.val])
    (seedConfig c (t.coreL/30)) (t.coreL/30) (t.coreSegs+t.haloSegs) (sourceFineCount c) i
    (by unfold sourceFineCount;split <;> simp) hidx (fun j=>(hv j).1) (fun j=>(hv j).2)
    (by simpa only [segmentByte,Nat.mul_comm] using hi.geometry.endBound) controls hd
  have he : (List.ofFn (fun j : Fin es.length=>(Gilbreath.Phase1.intervalTrace es[j.val].pq es[j.val].pc.val
      (t.coreL/30+i*65536) (t.coreL/30+(i+1)*65536)).map (fun h=>h-8*(t.coreL/30+i*65536)))).flatten=
      canonicalLocal (seedConfig c (segmentByte (t.coreL/30) i)) (activePrimes X t ev)
        (segmentByte (t.coreL/30) i) := by
    let f : PrimeProgram → List Nat:=fun e=>(Gilbreath.Phase1.intervalTrace e.pq e.pc.val
      (t.coreL/30+i*65536) (t.coreL/30+(i+1)*65536)).map (fun h=>h-8*(t.coreL/30+i*65536))
    change (List.ofFn (f ∘ (fun j : Fin es.length=>es[j.val]))).flatten=_
    rw [←List.map_ofFn,List.ofFn_getElem]
    simp only [f,List.flatMap_def,canonicalLocal,segmentByte,
      show i*65536=65536*i by omega,show (i+1)*65536=65536*i+65536 by omega]
    rfl
  rw [he] at hp
  simpa only [wholeSourcePrograms,segmentByte,show i*65536=65536*i by omega,
    show (i+1)*65536=65536*i+65536 by omega,Nat.add_assoc] using hp

theorem derived_queue (X : Nat) (c : Trace.Config) (t : Task) (ev : Events X)
    (hd : Completed X c t ev) :
    SuperSegment.QueueOrder (phase1 X c t ev) t.haloSegs (effectiveS0 c t) (queueOrder X c t ev) := by
  have hq := Phase2Queue.completed_output_permutation
    (Phase2Host.coreBlocks ((phase1 X c t ev).metadata.total-1) (phase1 X c t ev).coreGaps (decide (0<t.haloSegs)))
    (queueNeedFor X c t ev) ev.queueSteps ev.queueStale hd
  simpa only [SuperSegment.QueueOrder,Phase2Host.queue,Phase2Execution.buildQueue,queueOrder,queueState,queueNeedFor] using hq

theorem effectiveS0_supported (c : Trace.Config) (t : Task) (hc : Trace.ConfigValid c) :
    effectiveS0 c t=256 ∨ effectiveS0 c t=384 := by
  rcases hc with ⟨_,_,_,_,_,_,_,_,hs,_,_⟩
  unfold effectiveS0
  split
  · exact Or.inl rfl
  · exact hs


theorem word_zero (x : BitVec 32) (h : x.toNat=0) : x=0#32 := by
  apply BitVec.eq_of_toNat_eq
  exact h

theorem project_recordSemantics (X : Nat) (c : Trace.Config) (t : Task) (ev : Events X) (diagnosticG : Nat)
    (hc : Trace.ConfigValid c) (hX : X≤10^18) (ht : t∈tasks X c.nseg 0 S)
    (hd : Completed X c t ev) (ho : (superResult X c t ev).overflow=0#32)
    (hu : (superResult X c t ev).unresolved=0#32) :
    CertificateAssembly.RecordSemantics (project X t (superResult X c t ev) diagnosticG) := by
  have hi := derived_inputs X c t ev hc hX ht
  have hq := derived_queue X c t ev hd
  have heff := effectiveS0_supported c t hc
  have halign := TaskGeometry.generated_alignment X c.nseg 0 S t (by decide) ht
  have hstart := TaskGeometry.byte_start t halign
  have hcore := TaskGeometry.core_endpoint X t halign
  have hhalo := TaskGeometry.window_endpoint X t halign
  have hrun := SuperSegment.runSuper_exact (generatedBase X ev) (baseLimit X ev.outer+1)
    (t.coreL/30) t.coreSegs t.haloSegs X (configs X c t ev) (effectiveS0 c t) c.maxSteps
    ev.denseOther ev.sparseStale (queueOrder X c t ev) 160000 hi ho
  have hp := hrun.1
  have htotal := hrun.2.2.2.2.1
  rw [hp,hstart,hhalo] at htotal
  change (superResult X c t ev).totalGaps=(primeInterval t.coreL (haloH X t)).length-1 at htotal
  refine ⟨?_,?_,?_,?_⟩
  · have hh := hrun.2.2.1
    rw [hstart,hcore] at hh
    exact hh
  · have hh := hrun.2.2.2.1
    rw [hcore,hhalo] at hh
    exact hh
  · exact SuperSegment.runSuper_positive (generatedBase X ev) (t.coreL/30) t.coreSegs t.haloSegs X
      (configs X c t ev) (effectiveS0 c t) c.maxSteps ev.denseOther ev.sparseStale (queueOrder X c t ev) 160000
  · intro K hK hmax hh
    have hb := SuperSegment.runSuper_settled_at (generatedBase X ev) (baseLimit X ev.outer+1)
      (t.coreL/30) t.coreSegs t.haloSegs X (configs X c t ev) (effectiveS0 c t) c.maxSteps
      ev.denseOther ev.sparseStale (queueOrder X c t ev) 160000 hi hq heff ho hu K hK hmax
    dsimp only at hb
    have hf : SuperSegment.listHalfGap (primeInterval (30*(t.coreL/30))
        (windowH (t.coreL/30) (t.coreSegs+t.haloSegs) X))=
        CertificateAssembly.recordHalfGap (project X t (superResult X c t ev) diagnosticG) := by
      funext j
      simp only [SuperSegment.listHalfGap,CertificateAssembly.recordHalfGap,project,hstart,hhalo]
    rw [hf] at hb
    have hlen : CertificateAssembly.recordExtent (project X t (superResult X c t ev) diagnosticG) K≤
        Phase2Host.certifiedLength (superResult X c t ev).totalGaps (superResult X c t ev).coreGaps
          (decide (0<t.haloSegs)) K := by
      by_cases hz : t.haloSegs=0
      · simp only [CertificateAssembly.recordExtent,project,Phase2Host.certifiedLength,hz,
          show decide (0<(0:Nat))=false by decide,Bool.false_eq_true,ite_false]
        rw [htotal]
        exact Nat.min_le_right _ _
      · have hpHalo : 0<t.haloSegs := by omega
        have hg := TaskGeometry.generated_halo_flag X c.nseg t ht
        have hnonfinal : coreH X t<haloH X t := by
          apply (TaskGeometry.generated_halo_positive X c.nseg t ht).mpr
          by_cases hx : coreH X t<X
          · exact hx
          · rw [ite_eq_right hx] at hg
            omega
        have hcount : K≤(phase1 X c t ev).haloPrimes := hh hnonfinal
        have hpos : 1≤K := Nat.le_trans (SuperSegment.runSuper_positive (generatedBase X ev) (t.coreL/30)
          t.coreSegs t.haloSegs X (configs X c t ev) (effectiveS0 c t) c.maxSteps ev.denseOther ev.sparseStale
          (queueOrder X c t ev) 160000) hK
        have hcg := (SuperSegment.phase1_halo_extent (generatedBase X ev) (t.coreL/30) t.coreSegs t.haloSegs X
          (configs X c t ev) 160000 K hpHalo hpos hcount).1
        change (superResult X c t ev).coreGaps=(superResult X c t ev).phase1.corePrimes at hcg
        simp only [CertificateAssembly.recordExtent,project,Phase2Host.certifiedLength,hpHalo,decide_true,ite_true]
        rw [hcg,htotal]
        exact Nat.le_refl _
    intro j hj hk
    exact hb j hj (Nat.lt_of_lt_of_le hk (Nat.add_le_add_left hlen 0))

/-- One shared direct and coarse execution; each coarse prefix is read once
by its source subCTA family, whose output is shared by all fine destinations. -/
structure PhysicalEvents (X : Nat) where
  model : Events X
  direct : Gilbreath.ScatterProjection.FixedBufferControls
  coarse : Gilbreath.ScatterProjection.FixedBufferControls
  fine : Nat → Gilbreath.ScatterProjection.FixedBufferControls

def sourceTagged (X : Nat) (c : Trace.Config) (t : Task) (ev : Events X) : List (Bool × List Nat) :=
  let es:=sourceEntries X c t ev
  Gilbreath.ScatterProjection.taggedWholePrograms es.length (fun j=>es[j.val])
    (seedConfig c (t.coreL/30)) (t.coreL/30) (t.coreSegs+t.haloSegs) (sourceFineCount c)

def directSource (X : Nat) (c : Trace.Config) (t : Task) (ev : PhysicalEvents X) : List Nat :=
  (ev.direct.output (Gilbreath.ScatterProjection.directPrograms (sourceTagged X c t ev.model))).written

def coarseSource (X : Nat) (c : Trace.Config) (t : Task) (ev : PhysicalEvents X) : List Nat :=
  (ev.coarse.output (Gilbreath.ScatterProjection.coarsePrograms (sourceTagged X c t ev.model))).written

def encodedCoarse (X : Nat) (c : Trace.Config) (t : Task) (ev : PhysicalEvents X) (cb : Nat) : List Nat :=
  (coarseSource X c t ev).filterMap (Gilbreath.ScatterProjection.coarseRecordProjection
    (sourceFineCount c) (t.coreL/30) cb)

def sourceReadCtas (c : Trace.Config) (t : Task) : Nat :=
  if Gilbreath.ScatterProjection.sourceCoarseCount (t.coreSegs+t.haloSegs) (sourceFineCount c)≤16 then 16 else 8

def fineSource (X : Nat) (c : Trace.Config) (t : Task) (ev : PhysicalEvents X) (cb : Nat) : List Nat :=
  ((ev.fine cb).output (Gilbreath.FineScatterExecution.programs
    (encodedCoarse X c t ev cb) (sourceReadCtas c t))).written

def transportedBuckets (X : Nat) (c : Trace.Config) (t : Task) (ev : PhysicalEvents X) (i : Nat) : List Nat :=
  (directSource X c t ev).filterMap (Gilbreath.ScatterProjection.segmentProjection
    (segmentByte (t.coreL/30) i) (segmentByte (t.coreL/30) i+65536)) ++
  (fineSource X c t ev (i/sourceFineCount c)).filterMap
    (Gilbreath.ScatterProjection.fineRecordProjection (i%sourceFineCount c))

def PipelineCompleted (X : Nat) (c : Trace.Config) (t : Task) (ev : PhysicalEvents X) : Prop :=
  ev.direct.Completed (Gilbreath.ScatterProjection.directPrograms (sourceTagged X c t ev.model)) ∧
  ev.coarse.Completed (Gilbreath.ScatterProjection.coarsePrograms (sourceTagged X c t ev.model)) ∧
  ∀cb, cb<Gilbreath.ScatterProjection.sourceCoarseCount (t.coreSegs+t.haloSegs) (sourceFineCount c) →
    (ev.fine cb).Completed (Gilbreath.FineScatterExecution.programs (encodedCoarse X c t ev cb) (sourceReadCtas c t))

theorem transportedBuckets_canonical (X : Nat) (c : Trace.Config) (t : Task) (ev : PhysicalEvents X)
    (hi : Inputs (generatedBase X ev.model) (baseLimit X ev.model.outer+1) (t.coreL/30)
      t.coreSegs t.haloSegs X (configs X c t ev.model)) (hd : PipelineCompleted X c t ev)
    (i : Nat) (hidx : i<t.coreSegs+t.haloSegs) :
    (transportedBuckets X c t ev i).Perm
      (canonicalLocal (seedConfig c (segmentByte (t.coreL/30) i)) (activePrimes X t ev.model)
        (segmentByte (t.coreL/30) i)) := by
  let es:=sourceEntries X c t ev.model
  let F:=sourceFineCount c
  have hF : F=64 ∨ F=128 := by unfold F sourceFineCount;split <;> simp
  have hpos : 0<F := by rcases hF with h|h <;> omega
  have hid : (i/F)*F+i%F=i := by simpa only [Nat.mul_comm] using Nat.div_add_mod i F
  have hcb : i/F<Gilbreath.ScatterProjection.sourceCoarseCount (t.coreSegs+t.haloSegs) F := by
    rcases hF with h|h <;> simp only [h,Gilbreath.ScatterProjection.sourceCoarseCount] <;> omega
  have hctas : sourceReadCtas c t=8 ∨ sourceReadCtas c t=16 := by
    unfold sourceReadCtas;split <;> simp
  have hFine := Gilbreath.FineScatterExecution.completed_shared_projection (ev.fine (i/F))
    (encodedCoarse X c t ev (i/F)) (sourceReadCtas c t)
    (Gilbreath.ScatterProjection.fineRecordProjection (i%F)) hctas (hd.2.2 (i/F) hcb)
  have hv : ∀j : Fin es.length,71≤es[j.val].value ∧ es[j.val].value≤1000004096 := by
    intro j
    exact productionEntries_valid X c t ev.model hi _ (List.getElem_mem j.isLt)
  have hp := Gilbreath.ScatterProjection.completed_source_pipeline es.length (fun j=>es[j.val])
    (seedConfig c (t.coreL/30)) (t.coreL/30) (t.coreSegs+t.haloSegs) F (i/F) (i%F)
    hF (Nat.mod_lt i hpos) (by rw [hid];exact hidx) (fun j=>(hv j).1) (fun j=>(hv j).2)
    (by simpa only [segmentByte,Nat.mul_comm] using hi.geometry.endBound) ev.direct ev.coarse hd.1 hd.2.1
    ((fineSource X c t ev (i/F)).filterMap (Gilbreath.ScatterProjection.fineRecordProjection (i%F))) hFine
  rw [hid] at hp
  have he : (List.ofFn (fun j : Fin es.length=>(Gilbreath.Phase1.intervalTrace es[j.val].pq es[j.val].pc.val
      (t.coreL/30+i*65536) (t.coreL/30+(i+1)*65536)).map (fun h=>h-8*(t.coreL/30+i*65536)))).flatten=
      canonicalLocal (seedConfig c (segmentByte (t.coreL/30) i)) (activePrimes X t ev.model)
        (segmentByte (t.coreL/30) i) := by
    let f : PrimeProgram → List Nat:=fun e=>(Gilbreath.Phase1.intervalTrace e.pq e.pc.val
      (t.coreL/30+i*65536) (t.coreL/30+(i+1)*65536)).map (fun h=>h-8*(t.coreL/30+i*65536))
    change (List.ofFn (f ∘ (fun j : Fin es.length=>es[j.val]))).flatten=_
    rw [←List.map_ofFn,List.ofFn_getElem]
    simp only [f,List.flatMap_def,canonicalLocal,segmentByte,
      show i*65536=65536*i by omega,show (i+1)*65536=65536*i+65536 by omega]
    rfl
  rw [he] at hp
  simpa only [transportedBuckets,directSource,sourceTagged,segmentByte,
    show i*65536=65536*i by omega,show (i+1)*65536=65536*i+65536 by omega,Nat.add_assoc] using hp

def physicalChunks (X : Nat) (c : Trace.Config) (t : Task) (ev : PhysicalEvents X) : List (List Nat) :=
  (List.range (t.coreSegs+t.haloSegs)).map (fun i=>extractTransported
    (preparedConfig (configs X c t ev.model i)) (activePrimes X t ev.model) (segmentByte (t.coreL/30) i)
    (windowH (t.coreL/30) (t.coreSegs+t.haloSegs) X) (transportedBuckets X c t ev i))

theorem physicalChunks_eq (X : Nat) (c : Trace.Config) (t : Task) (ev : PhysicalEvents X)
    (hi : Inputs (generatedBase X ev.model) (baseLimit X ev.model.outer+1) (t.coreL/30)
      t.coreSegs t.haloSegs X (configs X c t ev.model)) (hd : PipelineCompleted X c t ev) :
    physicalChunks X c t ev=rawSegments (activePrimes X t ev.model) (t.coreL/30) (t.coreSegs+t.haloSegs)
      (windowH (t.coreL/30) (t.coreSegs+t.haloSegs) X) (fun i=>preparedConfig (configs X c t ev.model i)) := by
  unfold physicalChunks rawSegments
  apply List.map_congr_left
  intro i hidx
  have hidx' := List.mem_range.mp hidx
  apply extractTransported_eq
  exact (transportedBuckets_canonical X c t ev hi hd i hidx').trans
    (production_bucketLocal X c t ev.model hi i hidx').symm

def physicalPhase1 (X : Nat) (c : Trace.Config) (t : Task) (ev : PhysicalEvents X) : Phase1Host.Result :=
  assemblePhase1 (physicalChunks X c t ev) t.coreSegs t.haloSegs

theorem physicalPhase1_eq (X : Nat) (c : Trace.Config) (t : Task) (ev : PhysicalEvents X)
    (hi : Inputs (generatedBase X ev.model) (baseLimit X ev.model.outer+1) (t.coreL/30)
      t.coreSegs t.haloSegs X (configs X c t ev.model)) (hd : PipelineCompleted X c t ev) :
    physicalPhase1 X c t ev=phase1 X c t ev.model := by
  rw [physicalPhase1,physicalChunks_eq X c t ev hi hd]
  rfl

def physicalQueueState (X : Nat) (c : Trace.Config) (t : Task) (ev : PhysicalEvents X) : Phase2Queue.State :=
  let p1:=physicalPhase1 X c t ev
  let total:=p1.metadata.total-1
  let need:=Phase2Execution.queueNeed (Phase2Host.screenFlags (SuperSegment.input p1) total (effectiveS0 c t))
    (Phase2Host.totalBlocks total)
  Phase2Queue.run (Phase2Host.coreBlocks total p1.coreGaps (decide (0<t.haloSegs))) need
    ev.model.queueSteps (Phase2Queue.fresh ev.model.queueStale)

theorem physicalQueue_eq (X : Nat) (c : Trace.Config) (t : Task) (ev : PhysicalEvents X)
    (hi : Inputs (generatedBase X ev.model) (baseLimit X ev.model.outer+1) (t.coreL/30)
      t.coreSegs t.haloSegs X (configs X c t ev.model)) (hd : PipelineCompleted X c t ev) :
    physicalQueueState X c t ev=queueState X c t ev.model := by
  unfold physicalQueueState
  rw [physicalPhase1_eq X c t ev hi hd]
  rfl

def PhysicalCompleted (X : Nat) (c : Trace.Config) (t : Task) (ev : PhysicalEvents X) : Prop :=
  PipelineCompleted X c t ev ∧
  Phase2Queue.Completed (Phase2Host.coreBlocks ((physicalPhase1 X c t ev).metadata.total-1)
    (physicalPhase1 X c t ev).coreGaps (decide (0<t.haloSegs))) (physicalQueueState X c t ev)

theorem physical_completed_queue (X : Nat) (c : Trace.Config) (t : Task) (ev : PhysicalEvents X)
    (hi : Inputs (generatedBase X ev.model) (baseLimit X ev.model.outer+1) (t.coreL/30)
      t.coreSegs t.haloSegs X (configs X c t ev.model)) (hd : PhysicalCompleted X c t ev) :
    Completed X c t ev.model := by
  have hh := hd.2
  rw [physicalPhase1_eq X c t ev hi hd.1,physicalQueue_eq X c t ev hi hd.1] at hh
  exact hh

def physicalSuper (X : Nat) (c : Trace.Config) (t : Task) (ev : PhysicalEvents X) : SuperSegment.Result :=
  runWithPhase1 (physicalPhase1 X c t ev) t.haloSegs (effectiveS0 c t) c.maxSteps
    ev.model.denseOther ev.model.sparseStale (Phase2Queue.output (physicalQueueState X c t ev))

theorem physicalSuper_eq (X : Nat) (c : Trace.Config) (t : Task) (ev : PhysicalEvents X)
    (hi : Inputs (generatedBase X ev.model) (baseLimit X ev.model.outer+1) (t.coreL/30)
      t.coreSegs t.haloSegs X (configs X c t ev.model)) (hd : PipelineCompleted X c t ev) :
    physicalSuper X c t ev=superResult X c t ev.model := by
  have hq := physicalQueue_eq X c t ev hi hd
  unfold physicalSuper
  rw [physicalPhase1_eq X c t ev hi hd,hq]
  rfl

def physicalCoreG (X : Nat) (c : Trace.Config) (t : Task) (ev : PhysicalEvents X) : Nat :=
  let p1:=physicalPhase1 X c t ev
  Gilbreath.DiagnosticFields.fastCoreG (SuperSegment.input p1) (p1.metadata.total-1)
    p1.coreGaps (decide (0<t.haloSegs)) (effectiveS0 c t) c.maxSteps
    ev.model.denseOther ev.model.sparseStale (Phase2Queue.output (physicalQueueState X c t ev))

/-- Emission now consumes physically transported bucket outputs, literal fine
read schedules and the phase2 queue over the resulting physical gap buffer. -/
def Emit (X : Nat) (c : Trace.Config) (t : Task) (r : Trace.Record) : Prop :=
  Trace.ConfigValid c ∧ X≤10^18 ∧ t∈tasks X c.nseg 0 S ∧
    ∃ev : PhysicalEvents X, PhysicalCompleted X c t ev ∧
      r=project X t (physicalSuper X c t ev) (physicalCoreG X c t ev)

theorem emit_recordSemantics (X : Nat) (c : Trace.Config) (t : Task) (r : Trace.Record)
    (he : Emit X c t r) (hu : r.unresolved=0) (ho : r.overflow=0) :
    CertificateAssembly.RecordSemantics r := by
  rcases he with ⟨hc,hX,ht,ev,hd,hr⟩
  have hi := derived_inputs X c t ev.model hc hX ht
  subst r
  rw [physicalSuper_eq X c t ev hi hd.1] at hu ho ⊢
  exact project_recordSemantics X c t ev.model (physicalCoreG X c t ev) hc hX ht (physical_completed_queue X c t ev hi hd)
    (word_zero _ ho) (word_zero _ hu)

theorem emit_matches (X : Nat) (c : Trace.Config) (t : Task) (r : Trace.Record)
    (he : Emit X c t r) : TraceChain.Matches X t r := by
  rcases he with ⟨hc,hX,ht,ev,hd,hr⟩
  rw [hr]
  exact ⟨rfl,rfl,rfl,rfl⟩

end Gilbreath.ModeledProgram
