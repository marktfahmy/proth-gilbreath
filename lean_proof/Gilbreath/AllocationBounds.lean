import Gilbreath.TaskGeometry
import Gilbreath.SourceConfiguration

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

namespace Gilbreath.AllocationBounds
open Gilbreath Gilbreath.Trace Gilbreath.HostCoverage Gilbreath.Phase1Host
open Gilbreath.Phase1.Buckets

/-- Source alloc_p2_buffers uses ceil(max_gaps/1024)+64. -/
def phase2Capacity (flat : Nat) : Nat := (flat+1023)/1024+64

def initialFlatCapacity (nseg : Nat) : Nat := nseg*110000

/-- Largest source ensure_flat_gaps_cap growth from the proven candidate bound. -/
def maxFlatCapacity : Nat := 5368774676

def finePerCoarse (nseg : Nat) : Nat := if nseg≤4096 then 64 else 128

def maxCoarse (nseg : Nat) : Nat := (nseg+finePerCoarse nseg-1)/finePerCoarse nseg

theorem coarse_geometry (nseg : Nat) (hn : nseg≤8192) : maxCoarse nseg≤64 := by
  unfold maxCoarse finePerCoarse
  split <;> omega

theorem generated_count (X : Nat) (c : Trace.Config) (t : Task)
    (hc : ConfigValid c) (ht : t∈tasks X c.nseg 0 S) : t.coreSegs+t.haloSegs≤c.nseg := by
  have hs:=TaskGeometry.generated_shape X c.nseg 0 S t ht
  have hg:=task_shape X c.nseg t.sid t.coreL hc.1 hs.2.1
  rw [←hs.1] at hg
  omega

theorem initial_flat_bound (nseg : Nat) (hn : nseg≤8192) :
    initialFlatCapacity nseg≤maxFlatCapacity := by
  unfold initialFlatCapacity maxFlatCapacity
  omega

theorem resize_bound (need old : Nat) (hn : need≤2^32+16) (ho : old≤maxFlatCapacity) :
    ensureFlatCapacity need old≤maxFlatCapacity := by
  unfold ensureFlatCapacity maxFlatCapacity at *
  split <;> omega

theorem repeated_resizes_bound (needs : List Nat) (old : Nat)
    (hn : ∀n∈needs,n≤2^32+16) (ho : old≤maxFlatCapacity) :
    needs.foldl (fun cap need=>ensureFlatCapacity need cap) old≤maxFlatCapacity := by
  induction needs generalizing old with
  | nil => exact ho
  | cons n rest ih =>
    apply ih
    · intro k hk;exact hn k (by simp [hk])
    · exact resize_bound n old (hn n (by simp)) ho

theorem phase2_capacity_bound (flat : Nat) (hf : flat≤maxFlatCapacity) :
    phase2Capacity flat≤5243009 ∧ phase2Capacity flat<2^32 ∧
    phase2Capacity flat*16<2^64 ∧ flat*2<2^64 ∧ flat+1023<2^64 := by
  unfold phase2Capacity maxFlatCapacity at *
  omega

/-- Existing phase2 buffers are retained unless the newly computed need is
larger. This exactly preserves the allocation-size invariant across jobs. -/
def ensurePhase2Capacity (old flat : Nat) : Nat :=
  if phase2Capacity flat≤old then old else phase2Capacity flat

theorem phase2_resize_bound (old flat : Nat) (ho : old≤5243009) (hf : flat≤maxFlatCapacity) :
    ensurePhase2Capacity old flat≤5243009 ∧ phase2Capacity flat≤ensurePhase2Capacity old flat := by
  have hb:=(phase2_capacity_bound flat hf).1
  unfold ensurePhase2Capacity
  split <;> omega

theorem phase2_slots_cover (gaps flat : Nat) (hg : gaps≤flat) :
    (gaps+1023)/1024<phase2Capacity flat ∧ 64≤phase2Capacity flat := by
  unfold phase2Capacity
  have hd : (gaps+1023)/1024≤(flat+1023)/1024 :=
    Nat.div_le_div_right (Nat.add_le_add_right hg 1023)
  omega

/-- Source casts the quotient to uint32, then adds64. Both operations are
exact under the derived flat-buffer invariant. -/
theorem phase2_word_exact (flat : Nat) (hf : flat≤maxFlatCapacity) :
    (BitVec.ofNat 32 ((flat+1023)/1024)+64).toNat=phase2Capacity flat := by
  have hb:=(phase2_capacity_bound flat hf).2.1
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
  unfold phase2Capacity at *
  change (((flat+1023)/1024)%2^32+64)%2^32=(flat+1023)/1024+64
  omega

/-- Source size_t products are widened before multiplication. The intended
host ABI uses 64-bit size_t; allocation success is a separate runtime condition. -/
theorem segmented_bytes (nseg cap width : Nat) (hn : nseg≤8192)
    (hc : cap<2^32) (hw : width≤32) : nseg*cap*width<2^64 := by
  have hp:=Nat.mul_le_mul hn (Nat.le_of_lt hc)
  have hb:=Nat.mul_le_mul hp hw
  omega

/-- Every guarded element access is within the allocation, and its complete
byte range has a64-bit offset. This also applies to widened GPU pointer products. -/
theorem segmented_access (nseg cap width seg pos : Nat) (hn : nseg≤8192)
    (hc : cap<2^32) (hw : width≤32) (hs : seg<nseg) (hp : pos<cap) :
    seg*cap+pos<nseg*cap ∧
      (seg*cap+pos)*width+width≤nseg*cap*width ∧
      (seg*cap+pos)*width+width<2^64 := by
  have hm:=Nat.mul_le_mul_right cap (show seg+1≤nseg by omega)
  simp only [Nat.add_mul,Nat.one_mul] at hm
  have hi : seg*cap+pos+1≤nseg*cap := by omega
  have hb:=Nat.mul_le_mul_right width hi
  simp only [Nat.add_mul,Nat.one_mul] at hb
  have ha:=segmented_bytes nseg cap width hn hc hw
  have hb' : (seg*cap+pos)*width+width≤nseg*cap*width := by
    simpa only [Nat.add_mul] using hb
  exact ⟨by omega,hb',Nat.lt_of_le_of_lt hb' ha⟩

theorem flat_access (flat index : Nat) (hf : flat≤maxFlatCapacity) (hi : index<flat) :
    index*2+2≤flat*2 ∧ index*2+2<2^64 := by
  have hb:=(phase2_capacity_bound flat hf).2.2.2.1
  omega

theorem coarse_bytes (nseg cap : Nat) (hn : nseg≤8192) (hc : cap<2^32) :
    maxCoarse nseg*cap*4<2^64 := by
  have hg:=coarse_geometry nseg hn
  have hp:=Nat.mul_le_mul hg (Nat.le_of_lt hc)
  have hb:=Nat.mul_le_mul_right 4 hp
  omega

theorem small_arrays (nseg : Nat) (hn : nseg≤8192) :
    (nseg+1)*8<2^64 ∧ nseg*64<2^64 ∧ maxCoarse nseg*4<2^64 ∧
    (20081 : Nat)*4<2^64 := by
  have hc:=coarse_geometry nseg hn
  omega

theorem prime_entries_bytes (count : Nat) (hc : count≤2^32) : count*16<2^64 := by omega

theorem grow_capacity_alignment (bump cap : Nat) : growCap bump cap%4=0 := by
  unfold growCap
  omega

/-- The source's uint4-compatible capacity alignment is retained by every retry. -/
theorem retry_capacity_alignment (required bump cap : Nat) (hb : 1≤bump) (hc : cap%4=0) :
    retryCapacity required bump cap hb%4=0 := by
  rw [retryCapacity]
  split
  · exact hc
  · exact retry_capacity_alignment required bump (growCap bump cap) hb (grow_capacity_alignment bump cap)
termination_by required-cap
decreasing_by
  have _hp:=growCap_progress bump cap hb
  omega

/-- Separate live coarse and segment bucket retry bumps, plus gap-buffer retry.
No capacity or byte-size property of a correctly returned buffer is assumed. -/
theorem retry_allocations (nseg coarseRequired segmentRequired gapRequired coarseInitial : Nat)
    (hn : nseg≤8192) (hc : coarseRequired≤2468886648)
    (hs : segmentRequired≤2133342080) (hg : gapRequired≤524288)
    (hi : coarseInitial<2^32) :
    let coarseCap:=retryCapacity coarseRequired 131072 coarseInitial (by decide)
    let segmentCap:=retryCapacity segmentRequired 32768 524288 (by decide)
    let gapCap:=retryCapacity gapRequired 4096 160000 (by decide)
    coarseCap<2^32 ∧ segmentCap<2^32 ∧ gapCap<2^32 ∧
      maxCoarse nseg*coarseCap*4<2^64 ∧ nseg*segmentCap*4<2^64 ∧ nseg*gapCap*2<2^64 := by
  dsimp only
  have hco:=Phase1Host.coarse_retry_u32 coarseRequired coarseInitial hc hi
  have hse:=Phase1Host.bucket_retry_u32 segmentRequired 524288 hs (by decide)
  have hga:=Phase1Host.gap_retry_u32 gapRequired 160000 hg (by decide)
  exact ⟨hco,hse,hga,coarse_bytes nseg _ hn hco,
    segmented_bytes nseg _ 4 hn hse (by decide),segmented_bytes nseg _ 2 hn hga (by decide)⟩

/-- Valid phase1 inputs derive extracted-count, gap retry, flat-resize and
phase2 queue/result allocation bounds. The engine nseg, not just this task's
segment count, is used in each segmented allocation product. -/
theorem phase1_allocations (ps : List Nat) (cover base core halo limit nseg : Nat)
    (cfg : Nat → GpuSieveExecution.Config) (gapInitial : Nat)
    (h : Inputs ps cover base core halo limit cfg) (hn : nseg≤8192)
    (hcount : core+halo≤nseg) (hgap : gapInitial<2^32)
    (hcut : ∀i,i<core+halo → 98304≤(cfg i).pcut)
    (hcap : ∀i,i<core+halo → (cfg i).bucketCap<2^32) :
    let r:=runPhase1 ps base core halo limit cfg gapInitial
    let flat:=ensureFlatCapacity (r.primeList.length-1+16) (initialFlatCapacity nseg)
    r.primeList.length≤2^32 ∧ r.gapCapacity<2^32 ∧ nseg*r.gapCapacity*2<2^64 ∧
      flat≤maxFlatCapacity ∧ flat*2<2^64 ∧ phase2Capacity flat<2^32 ∧ phase2Capacity flat*16<2^64 ∧
      ∀i,i<core+halo → nseg*(preparedConfig (cfg i)).bucketCap*4<2^64 := by
  dsimp only
  have htotal:=runPhase1_total_u64 ps base core halo limit cfg gapInitial (by omega)
  have hrun:=runPhase1_runtime_u32 ps cover base core halo limit cfg gapInitial h hcut hcap hgap
  have hflat:=resize_bound ((runPhase1 ps base core halo limit cfg gapInitial).primeList.length-1+16)
    (initialFlatCapacity nseg) (by dsimp only at htotal;omega) (initial_flat_bound nseg hn)
  have hp2:=phase2_capacity_bound _ hflat
  refine ⟨htotal.1,hrun.1,segmented_bytes nseg _ 2 hn hrun.1 (by decide),hflat,hp2.2.2.2.1,
    hp2.2.1,hp2.2.2.1,?_⟩
  intro i hi
  exact segmented_bytes nseg _ 4 hn (hrun.2 i hi).1 (by decide)

/-- Each source task advances by at least one full1966080-integer segment.
This tighter count, rather than the coarse count≤X, bounds host vector bytes. -/
theorem task_count_segments (X nseg sid L : Nat) :
    (tasks X nseg sid L).length*1966080≤X-L+1966080 := by
  by_cases h : L<X ∧ 2≤nseg
  · rw [tasks_step X nseg sid L h.2 h.1,List.length_cons,Nat.succ_mul]
    have hshape:=task_shape X nseg sid L h.2 h.1
    have hstep : L+1966080≤rawH (makeTask X nseg sid L) := by
      have hm:=Nat.mul_le_mul_right 1966080 hshape.1
      change L+1966080≤L+(makeTask X nseg sid L).coreSegs*1966080
      omega
    by_cases hend : rawH (makeTask X nseg sid L)<X
    · have hi:=task_count_segments X nseg (sid+1) (rawH (makeTask X nseg sid L))
      have hsub : X-rawH (makeTask X nseg sid L)+1966080+1966080≤X-L+1966080 := by
        clear hi
        omega
      exact Nat.le_trans (Nat.add_le_add_right hi 1966080) hsub
    · rw [tasks_done X nseg (sid+1) _ (by omega),List.length_nil,Nat.zero_mul]
      omega
  · rw [tasks]
    simp [h]
termination_by X-L
decreasing_by
  have _hp:=task_progress X nseg sid L h.2 h.1
  omega

theorem host_task_allocations (X nseg sid L : Nat) (hX : X≤10^18) :
    (tasks X nseg sid L).length≤508626302084 ∧
    (tasks X nseg sid L).length*24<2^64 ∧
    (tasks X nseg sid L).length*8<2^64 := by
  have hc:=task_count_segments X nseg sid L
  omega

/-- Supported sparse source defaults supply the gap-capacity initialization;
generated task geometry supplies the source task-versus-engine size bound. -/
theorem supported_phase1_allocations (source : SourceConfiguration.SourceConfig)
    (hs : SourceConfiguration.Supported source) (X : Nat) (t : Task)
    (ht : t∈tasks X source.trace.nseg 0 S) (ps : List Nat) (cover : Nat)
    (cfg : Nat → GpuSieveExecution.Config)
    (h : Inputs ps cover (t.coreL/30) t.coreSegs t.haloSegs X cfg)
    (hcut : ∀i,i<t.coreSegs+t.haloSegs → 98304≤(cfg i).pcut)
    (hcap : ∀i,i<t.coreSegs+t.haloSegs → (cfg i).bucketCap<2^32) :
    let r:=runPhase1 ps (t.coreL/30) t.coreSegs t.haloSegs X cfg source.segmentGapCapacity
    let flat:=ensureFlatCapacity (r.primeList.length-1+16) (initialFlatCapacity source.trace.nseg)
    r.primeList.length≤2^32 ∧ r.gapCapacity<2^32 ∧ source.trace.nseg*r.gapCapacity*2<2^64 ∧
      flat≤maxFlatCapacity ∧ flat*2<2^64 ∧ phase2Capacity flat<2^32 ∧ phase2Capacity flat*16<2^64 ∧
      ∀i,i<t.coreSegs+t.haloSegs → source.trace.nseg*(preparedConfig (cfg i)).bucketCap*4<2^64 := by
  apply phase1_allocations ps cover (t.coreL/30) t.coreSegs t.haloSegs X source.trace.nseg cfg
    source.segmentGapCapacity h hs.1.2.1 (generated_count X source.trace t hs.1 ht) _ hcut hcap
  rw [hs.2.2.2]
  decide

end Gilbreath.AllocationBounds
