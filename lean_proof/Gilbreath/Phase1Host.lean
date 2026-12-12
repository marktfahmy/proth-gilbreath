import Gilbreath.GpuSieveExecution
import Gilbreath.RootCorrection

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace Gilbreath.Phase1Host
open Gilbreath.Problem Gilbreath.Wheel Gilbreath.WheelPrimality Gilbreath.Phase1 Gilbreath.Phase1.Buckets
open Gilbreath.GpuSieveExecution Gilbreath.Extraction Gilbreath.HostCoverage

def segmentByte (base i : Nat) : Nat := base+65536*i

def windowH (base count limit : Nat) : Nat := min limit (30*segmentByte base count)

def activeRoot (H : Nat) : Nat := Nat.sqrt (H-1)

def activeBase (ps : List Nat) (H : Nat) : List Nat := ps.filter (fun p => p≤activeRoot H)

/-- CPU metadata vector skips exactly the source's p<=5 entries. -/
def entryPrimes (ps : List Nat) : List Nat := ps.filter (fun p => 5<p)

def upperBoundPos (ps : List Nat) (root : Nat) : Nat := (ps.takeWhile (fun p => p≤root)).length

def activePrimeEnd (ps : List Nat) (H : Nat) : Nat :=
  if H≤49 then 0 else let pos:=upperBoundPos ps (activeRoot H); if pos≤3 then 0 else pos-3

/-- Source host max-cutoff indices are monotone scans in the sorted entry vector. -/
def cutoffEnd (ps : List Nat) (cut : Nat) : Nat := upperBoundPos (entryPrimes ps) cut

def clippedCutoff (ps : List Nat) (H cut : Nat) : Nat := min (cutoffEnd ps cut) (activePrimeEnd ps H)

def rawSegments (ps : List Nat) (base count H : Nat) (cfg : Nat → Config) : List (List Nat) :=
  (List.range count).map (fun i => sourceSegment ps (segmentByte base i) H (cfg i))

/-- Exact source invalid-gap branch; accepted values are cast to uint16. -/
def checkedLink : Option Nat → Option Nat → List Nat
  | some a,some b => if GapValid a b then [(BitVec.ofNat 16 ((b-a)/2)).toNat] else []
  | _,_ => []

def linkFlag : Option Nat → Option Nat → Bool
  | some a,some b => !decide (GapValid a b)
  | _,_ => false

def checkedFrom (prev : Option Nat) : List Nat → List Nat
  | [] => []
  | p::ps => checkedLink prev (some p) ++ checkedFrom (some p) ps

theorem checkedLink_exact (prev next : Option Nat) (h : linkFlag prev next=false) :
    checkedLink prev next=link prev next := by
  cases prev with
  | none => cases next <;> rfl
  | some a =>
    cases next with
    | none => rfl
    | some b =>
      have hg : GapValid a b := by simpa [linkFlag] using h
      have hc := (narrowing_exact a b hg).2.2.2
      simp only [checkedLink,hg,ite_true,link,Gilbreath.Extraction.halfGap] at hc ⊢
      rw [hc]

theorem checkedFrom_exact (prev : Option Nat) (ps : List Nat) (h : overflow prev ps=false) :
    checkedFrom prev ps=gapsFrom prev ps := by
  induction ps generalizing prev with
  | nil => rfl
  | cons p ps ih =>
    have hh : linkFlag prev (some p)=false ∧ overflow (some p) ps=false := by
      cases prev <;> simpa [linkFlag,overflow] using h
    rw [checkedFrom,checkedLink_exact _ _ hh.1,ih _ hh.2]
    rfl

def checkedStored : List (List Nat) → List Nat
  | [] => []
  | []::rest => checkedStored rest
  | (p::ps)::rest => checkedFrom none (p::ps) ++
      checkedLink (lastAfter none (p::ps)) (nextFirst rest) ++ checkedStored rest

def chunkFlags : List (List Nat) → Bool
  | [] => false
  | []::rest => chunkFlags rest
  | (p::ps)::rest => overflow none (p::ps) ||
      linkFlag (lastAfter none (p::ps)) (nextFirst rest) || chunkFlags rest

theorem overflow_append (prev : Option Nat) (xs ys : List Nat) :
    overflow prev (xs++ys)=(overflow prev xs || overflow (lastAfter prev xs) ys) := by
  induction xs generalizing prev with
  | nil => simp [overflow,lastAfter]
  | cons p xs ih => cases prev <;> simp [overflow,lastAfter,ih,Bool.or_assoc]

theorem overflow_predecessor (prev : Option Nat) (xs : List Nat) :
    overflow prev xs=(linkFlag prev xs.head? || overflow none xs) := by
  cases xs with
  | nil => cases prev <;> rfl
  | cons p ps => cases prev <;> simp [overflow,linkFlag]

theorem chunkFlags_exact (chunks : List (List Nat)) :
    chunkFlags chunks=overflow none (flatten chunks) := by
  induction chunks with
  | nil => rfl
  | cons xs rest ih =>
    cases xs with
    | nil => simpa [chunkFlags,flatten] using ih
    | cons p ps =>
      rw [chunkFlags,flatten,overflow_append,
        overflow_predecessor (lastAfter none (p::ps)) (flatten rest),←nextFirst_flatten,ih]
      simp [Bool.or_assoc]

theorem checkedStored_exact (chunks : List (List Nat)) (h : chunkFlags chunks=false) :
    checkedStored chunks=halfGaps (flatten chunks) := by
  have hstore : checkedStored chunks=storedChunks chunks := by
    induction chunks with
    | nil => rfl
    | cons xs rest ih =>
      cases xs with
      | nil => simpa [checkedStored,storedChunks] using ih (by simpa [chunkFlags] using h)
      | cons p ps =>
        have hh : overflow none (p::ps)=false ∧
            linkFlag (lastAfter none (p::ps)) (nextFirst rest)=false ∧ chunkFlags rest=false := by
          simpa only [chunkFlags,Bool.or_eq_false_iff,and_assoc] using h
        rw [checkedStored,checkedFrom_exact _ _ hh.1,checkedLink_exact _ _ hh.2.1,ih hh.2.2]
        rfl
  rw [hstore,storedChunks_exact]

/-- Metadata scan computes cumulative offsets and per-core/halo counts. -/
structure HostCounts where
  offsets : List Nat
  total : Nat
  core : Nat
  halo : Nat
  deriving Repr

def scanCounts (coreSegs index total core halo : Nat) : List (List Nat) → HostCounts
  | [] => ⟨[total],total,core,halo⟩
  | ps::rest =>
      let next := if index<coreSegs then
        scanCounts coreSegs (index+1) (total+ps.length) (core+ps.length) halo rest
      else scanCounts coreSegs (index+1) (total+ps.length) core (halo+ps.length) rest
      {next with offsets:=total::next.offsets}

structure Result where
  segments : List (List Nat)
  primeList : List Nat
  flatGaps : List Nat
  metadata : HostCounts
  corePrimes : Nat
  haloPrimes : Nat
  coreGaps : Nat
  flags : Bool
  gapCapacity : Nat
  deriving Repr

def maximumCount : List (List Nat) → Nat
  | [] => 0
  | ps::rest => max ps.length (maximumCount rest)

/-- Source reset starts every capacity attempt from an empty global reservation
state. The retry routine grows until the actual emitted reservation count fits. -/
def preparedConfig (cfg : Config) : Config :=
  {cfg with bucketCap:=retryCapacity cfg.reservationOrder.flatten.length 32768 cfg.bucketCap (by decide)}

/-- Operational Phase1 projection: generated segments, source casts/guards,
host count scan and skip-empty seam compaction. -/
def runPhase1 (basePrimes : List Nat) (base coreSegs haloSegs limit : Nat)
    (cfg : Nat → Config) (initialGapCapacity : Nat := 160000) : Result :=
  let count:=coreSegs+haloSegs
  let H:=windowH base count limit
  let ps:=activeBase basePrimes H
  let chunks:=rawSegments ps base count H (fun i => preparedConfig (cfg i))
  let metadata:=scanCounts coreSegs 0 0 0 0 chunks
  ⟨chunks,flatten chunks,checkedStored chunks,metadata,metadata.core,metadata.halo,
    coreGapCount (decide (0<haloSegs)) metadata.core metadata.halo,
    chunkFlags chunks,retryCapacity (maximumCount chunks) 4096 initialGapCapacity (by decide)⟩

theorem filter_le_primesBelow (cover root : Nat) (hr : root<cover) :
    (primesBelow cover).filter (fun p => p≤root)=primesBelow (root+1) := by
  have ha : ((primesBelow cover).filter (fun p => p≤root)).Pairwise (·<·) := List.Pairwise.filter _ (primesBelow_ordered cover)
  have hb := primesBelow_ordered (root+1)
  apply List.Perm.eq_of_pairwise (fun a b _ _ hab hba => by omega) ha hb
  apply (List.perm_ext_iff_of_nodup (ha.imp (by intro a b hab;omega)) (hb.imp (by intro a b hab;omega))).mpr
  intro p
  simp only [List.mem_filter,mem_primesBelow,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hc,hp⟩,hr⟩
    exact ⟨by omega,hp⟩
  · rintro ⟨hr',hp⟩
    exact ⟨⟨by omega,hp⟩,by omega⟩

theorem activeBase_exact (ps : List Nat) (cover H : Nat) (hps : ps=primesBelow cover)
    (hr : activeRoot H<cover) : activeBase ps H=primesBelow (activeRoot H+1) := by
  rw [activeBase,hps,filter_le_primesBelow cover _ hr]

theorem activeRoot_coverage (H : Nat) (hH : 0<H) : H≤(activeRoot H+1)*(activeRoot H+1) := by
  have hh := Nat.lt_succ_sqrt (H-1)
  change H-1<(activeRoot H+1)*(activeRoot H+1) at hh
  omega

theorem activeRoot_max (H : Nat) (hH : H≤1000000020000000000) : activeRoot H+1≤1000004097 := by
  have hs := Nat.sqrt_le (H-1)
  change activeRoot H*activeRoot H≤H-1 at hs
  by_cases hm : activeRoot H+1≤1000004097
  · exact hm
  · have hp := Nat.mul_le_mul (show 1000004097≤activeRoot H by omega) (show 1000004097≤activeRoot H by omega)
    omega

theorem preparedConfig_schedule (cfg : Config) (ps : List Nat) (base : Nat)
    (h : ValidSchedule cfg ps base) : ValidSchedule (preparedConfig cfg) ps base := h

theorem preparedConfig_success (cfg : Config) : (bucketResult (preparedConfig cfg)).overflow=false := by
  apply reserveBatches_safe
  · rfl
  · change 0+cfg.reservationOrder.flatten.length≤retryCapacity cfg.reservationOrder.flatten.length 32768 cfg.bucketCap (by decide)
    simpa only [Nat.zero_add] using retryCapacity_sufficient cfg.reservationOrder.flatten.length 32768 cfg.bucketCap (by decide)

theorem preparedConfig_geometry (cfg : Config) (base limit cover : Nat)
    (h : ProductionGeometry cfg base limit cover) : ProductionGeometry (preparedConfig cfg) base limit cover := h

theorem segment_input_root (base count limit i : Nat) (hi : i<count) :
    min (windowH base count limit) (30*(segmentByte base i+65536))≤windowH base count limit := Nat.min_le_left _ _

theorem segment_endpoint (base count limit i : Nat) (hi : i<count) :
    min (windowH base count limit) (30*(segmentByte base i+65536))=
      min limit (30*segmentByte base (i+1)) := by
  unfold windowH segmentByte
  have hm := Nat.mul_le_mul_left 65536 (show i+1≤count by omega)
  omega

/-- Concatenation of source-aligned clipped segment intervals, with all empty
suffixes included, telescopes to the single super-segment interval. -/
def intervalSegments (base start count limit : Nat) : List (List Nat) :=
  ((List.range count).map (fun i => primeInterval (30*segmentByte base (start+i))
    (min limit (30*segmentByte base (start+i+1)))))

theorem intervalSegments_exact (base start count limit : Nat)
    (hstart : 30*segmentByte base (start+count-1)<limit ∨ count=0) :
    flatten (intervalSegments base start count limit)=
      primeInterval (30*segmentByte base start) (min limit (30*segmentByte base (start+count))) := by
  induction count generalizing start with
  | zero =>
    simp only [intervalSegments,List.range_zero,List.map_nil,flatten,Nat.add_zero]
    exact (primeInterval_empty _ _ (Nat.min_le_right _ _)).symm
  | succ count ih =>
    by_cases hz : count=0
    · subst count
      simp [intervalSegments,flatten]
    have hr : List.range (count+1)=0::(List.range count).map Nat.succ := List.range_succ_eq_map
    simp only [intervalSegments,hr,List.map_cons,List.map_map,Function.comp_def,flatten,Nat.add_zero]
    have hrest : ((List.range count).map (fun x => primeInterval (30*segmentByte base (start+(x+1)))
      (min limit (30*segmentByte base (start+(x+1)+1)))))=intervalSegments base (start+1) count limit := by
      unfold intervalSegments
      apply List.map_congr_left
      intro i hi
      rw [show start+(i+1)=start+1+i by omega]
    have hnext : 30*segmentByte base (start+1+count-1)<limit ∨ count=0 := by
      rcases hstart with hs|hs
      · left
        rw [show start+1+count-1=start+(count+1)-1 by omega]
        exact hs
      · omega
    rw [hrest,ih (start+1) hnext]
    have hs : 30*segmentByte base (start+count)<limit := by
      rcases hstart with hs|hs
      · simpa [Nat.add_assoc] using hs
      · omega
    have hm : 30*segmentByte base (start+1)≤limit := by
      unfold segmentByte at hs ⊢
      omega
    rw [Nat.min_eq_right hm]
    have ht : start+1+count=start+(count+1) := by omega
    rw [ht]
    apply primeInterval_split
    · unfold segmentByte;omega
    · unfold segmentByte at hs ⊢
      omega

structure Geometry (base count limit : Nat) : Prop where
  positive : 0<count
  start : 65536≤base
  lastStart : 30*segmentByte base (count-1)<limit
  endBound : 30*segmentByte base count≤1000000020000000000

theorem segment_geometry (base count limit i : Nat) (hg : Geometry base count limit) (hi : i<count) :
    65536≤segmentByte base i ∧ 30*segmentByte base i<windowH base count limit ∧
      30*(segmentByte base i+65536)≤1000000020000000000 := by
  have hlast := hg.lastStart
  have hend := hg.endBound
  have hs := hg.start
  have hm := Nat.mul_le_mul_left 65536 (show i+1≤count by omega)
  have hm' := Nat.mul_le_mul_left 65536 (show i≤count-1 by omega)
  unfold windowH segmentByte at *
  omega

theorem rawSegments_exact (basePrimes : List Nat) (cover base count limit : Nat) (cfg : Nat → Config)
    (hps : basePrimes=primesBelow cover) (hcover : activeRoot (windowH base count limit)<cover)
    (hg : Geometry base count limit)
    (hcuts : ∀i, i<count → 71≤(cfg i).ppriv ∧ (cfg i).ppriv≤(cfg i).pcut ∧ (cfg i).pcut≤(cfg i).pmed)
    (hsplit : ∀i, i<count → ∀e∈largeEntries (activeBase basePrimes (windowH base count limit)),
      segmentByte base i≤(cfg i).splitByte e.value ∧ (cfg i).splitByte e.value≤endByte (segmentByte base i))
    (hschedule : ∀i, i<count → ValidSchedule (cfg i) (activeBase basePrimes (windowH base count limit)) (segmentByte base i)) :
    rawSegments (activeBase basePrimes (windowH base count limit)) base count (windowH base count limit)
      (fun i => preparedConfig (cfg i))=intervalSegments base 0 count limit := by
  have ha := activeBase_exact basePrimes cover (windowH base count limit) hps hcover
  have hHpos : 0<windowH base count limit := by
    have hh := (segment_geometry base count limit 0 hg hg.positive).2.1
    omega
  have hHbound : windowH base count limit≤1000000020000000000 :=
    Nat.le_trans (Nat.min_le_right _ _) hg.endBound
  unfold rawSegments intervalSegments
  apply List.map_congr_left
  intro i hi
  have hii : i<count := List.mem_range.mp hi
  have hgi := segment_geometry base count limit i hg hii
  have hprod : ProductionGeometry (preparedConfig (cfg i)) (segmentByte base i) (windowH base count limit)
      (activeRoot (windowH base count limit)+1) := by
    have hc := hcuts i hii
    refine ⟨hc.1,hc.2.1,hc.2.2,hgi.1,hgi.2.1,hgi.2.2,activeRoot_max _ hHbound,?_⟩
    exact Nat.le_trans (Nat.min_le_left _ _) (activeRoot_coverage _ hHpos)
  rw [sourceSegment_production _ _ _ _ _ ha hprod (hsplit i hii)
    (preparedConfig_schedule _ _ _ (hschedule i hii)) (preparedConfig_success _)]
  rw [segment_endpoint base count limit i hii]
  simp only [Nat.zero_add]

theorem runPhase1_primes (basePrimes : List Nat) (cover base core halo limit : Nat) (cfg : Nat → Config)
    (initialGapCapacity : Nat)
    (hps : basePrimes=primesBelow cover) (hcover : activeRoot (windowH base (core+halo) limit)<cover)
    (hg : Geometry base (core+halo) limit)
    (hcuts : ∀i, i<core+halo → 71≤(cfg i).ppriv ∧ (cfg i).ppriv≤(cfg i).pcut ∧ (cfg i).pcut≤(cfg i).pmed)
    (hsplit : ∀i, i<core+halo → ∀e∈largeEntries (activeBase basePrimes (windowH base (core+halo) limit)),
      segmentByte base i≤(cfg i).splitByte e.value ∧ (cfg i).splitByte e.value≤endByte (segmentByte base i))
    (hschedule : ∀i, i<core+halo → ValidSchedule (cfg i) (activeBase basePrimes (windowH base (core+halo) limit)) (segmentByte base i)) :
    (runPhase1 basePrimes base core halo limit cfg initialGapCapacity).primeList=
      primeInterval (30*base) (windowH base (core+halo) limit) := by
  change flatten (rawSegments _ base (core+halo) _ _)=_
  rw [rawSegments_exact basePrimes cover base (core+halo) limit cfg hps hcover hg hcuts hsplit hschedule]
  rw [intervalSegments_exact base 0 (core+halo) limit (Or.inl (by simpa using hg.lastStart))]
  simp only [segmentByte,windowH,Nat.zero_add,Nat.mul_zero,Nat.add_zero]

theorem runPhase1_flatGaps (basePrimes : List Nat) (base core halo limit : Nat) (cfg : Nat → Config)
    (initialGapCapacity : Nat) (h : (runPhase1 basePrimes base core halo limit cfg initialGapCapacity).flags=false) :
    (runPhase1 basePrimes base core halo limit cfg initialGapCapacity).flatGaps=
      halfGaps (runPhase1 basePrimes base core halo limit cfg initialGapCapacity).primeList :=
  checkedStored_exact _ h

theorem runPhase1_cast_bounds (basePrimes : List Nat) (base core halo limit : Nat) (cfg : Nat → Config)
    (initialGapCapacity : Nat) (h : (runPhase1 basePrimes base core halo limit cfg initialGapCapacity).flags=false) :
    ∀g∈(runPhase1 basePrimes base core halo limit cfg initialGapCapacity).flatGaps, 0<g ∧ g≤2048 := by
  rw [runPhase1_flatGaps _ _ _ _ _ _ _ h]
  apply emitted_bounds none
  apply (overflow_false_iff none _).mp
  exact Eq.trans (chunkFlags_exact _).symm h

theorem flatten_append (a b : List (List Nat)) : flatten (a++b)=flatten a++flatten b := by
  induction a with
  | nil => rfl
  | cons ps rest ih => simp [flatten,ih,List.append_assoc]

theorem scanCounts_values (coreSegs index total core halo : Nat) (chunks : List (List Nat)) :
    (scanCounts coreSegs index total core halo chunks).total=total+(flatten chunks).length ∧
    (scanCounts coreSegs index total core halo chunks).core=core+(flatten (chunks.take (coreSegs-index))).length ∧
    (scanCounts coreSegs index total core halo chunks).halo=halo+(flatten (chunks.drop (coreSegs-index))).length := by
  induction chunks generalizing index total core halo with
  | nil => simp [scanCounts,flatten]
  | cons ps rest ih =>
    by_cases hc : index<coreSegs
    · have hr : coreSegs-index=(coreSegs-(index+1))+1 := by omega
      have hh := ih (index+1) (total+ps.length) (core+ps.length) halo
      simp only [scanCounts,hc,ite_true,hr,List.take_succ_cons,List.drop_succ_cons,flatten,List.length_append]
      exact ⟨by omega,by omega,hh.2.2⟩
    · have hr : coreSegs-index=0 := by omega
      have hr' : coreSegs-(index+1)=0 := by omega
      have hh := ih (index+1) (total+ps.length) core (halo+ps.length)
      simp only [hr',List.take_zero,List.drop_zero,flatten,List.length_nil,Nat.add_zero] at hh
      simp only [scanCounts,hc,ite_false,hr,List.take_zero,List.drop_zero,flatten,List.length_append,List.length_nil,Nat.add_zero]
      exact ⟨by omega,hh.2.1,by omega⟩

theorem scanCounts_offset (coreSegs index total core halo : Nat) (chunks : List (List Nat))
    (n : Nat) (hn : n≤chunks.length) :
    (scanCounts coreSegs index total core halo chunks).offsets[n]?=some (total+primeOffset chunks n) := by
  induction chunks generalizing n index total core halo with
  | nil =>
    have hz : n=0 := by simpa using hn
    subst n
    simp [scanCounts,primeOffset]
  | cons ps rest ih =>
    cases n with
    | zero => simp [scanCounts,primeOffset]
    | succ n =>
      have hn' : n≤rest.length := by simpa using hn
      have ho : primeOffset (ps::rest) (n+1)=ps.length+primeOffset rest n := by
        simp [primeOffset,List.take_succ_cons]
      rw [scanCounts]
      split <;> simp only [List.getElem?_cons_succ] <;>
        rw [ih _ _ _ _ _ hn',ho] <;> congr 1 <;> omega

theorem maximumCount_member (chunks : List (List Nat)) (ps : List Nat) (hp : ps∈chunks) : ps.length≤maximumCount chunks := by
  induction chunks with
  | nil => simp at hp
  | cons xs rest ih =>
    rcases List.mem_cons.mp hp with he|he
    · subst ps;exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih he) (Nat.le_max_right _ _)

theorem runPhase1_gap_capacity (basePrimes : List Nat) (base core halo limit : Nat) (cfg : Nat → Config)
    (initialGapCapacity : Nat) :
    ∀ps∈(runPhase1 basePrimes base core halo limit cfg initialGapCapacity).segments,
      ps.length≤(runPhase1 basePrimes base core halo limit cfg initialGapCapacity).gapCapacity := by
  intro ps hp
  exact Nat.le_trans (maximumCount_member _ ps hp) (retryCapacity_sufficient _ 4096 initialGapCapacity (by decide))

theorem runPhase1_metadata (basePrimes : List Nat) (base core halo limit : Nat) (cfg : Nat → Config)
    (initialGapCapacity : Nat) :
    let r:=runPhase1 basePrimes base core halo limit cfg initialGapCapacity
    r.metadata.total=r.primeList.length ∧
    r.corePrimes=(flatten (r.segments.take core)).length ∧
    r.haloPrimes=(flatten (r.segments.drop core)).length := by
  have hh := scanCounts_values core 0 0 0 0
    (runPhase1 basePrimes base core halo limit cfg initialGapCapacity).segments
  simpa only [runPhase1,Nat.sub_zero,Nat.zero_add] using hh

theorem runPhase1_offsets (basePrimes : List Nat) (base core halo limit : Nat) (cfg : Nat → Config)
    (initialGapCapacity n : Nat)
    (hn : n≤(runPhase1 basePrimes base core halo limit cfg initialGapCapacity).segments.length) :
    let r:=runPhase1 basePrimes base core halo limit cfg initialGapCapacity
    r.metadata.offsets[n]?=some (flatten (r.segments.take n)).length := by
  have hh := scanCounts_offset core 0 0 0 0
    (runPhase1 basePrimes base core halo limit cfg initialGapCapacity).segments n hn
  simpa only [runPhase1,Nat.zero_add,primeOffset_exact] using hh

theorem intervalSegments_take (base start count limit n : Nat) (hn : n≤count) :
    (intervalSegments base start count limit).take n=intervalSegments base start n limit := by
  unfold intervalSegments
  rw [←List.map_take,List.take_range,Nat.min_eq_left hn]

theorem intervalSegments_drop (base start count limit n : Nat) (hn : n≤count) :
    (intervalSegments base start count limit).drop n=intervalSegments base (start+n) (count-n) limit := by
  unfold intervalSegments
  rw [←List.map_drop,List.range_eq_range',List.drop_range',List.range'_eq_map_range]
  simp only [List.map_map,Function.comp_def,Nat.mul_one,Nat.zero_add]
  apply List.map_congr_left
  intro i hi
  rw [show start+(n+i)=start+n+i by omega]


/-- Ordinary source inputs and per-segment execution scheduling; no desired
bitmap, prime-list or gap-buffer equality is a field. -/
structure Inputs (ps : List Nat) (cover base core halo limit : Nat) (cfg : Nat → Config) : Prop where
  baseExact : ps=primesBelow cover
  rootCovered : activeRoot (windowH base (core+halo) limit)<cover
  geometry : Geometry base (core+halo) limit
  cuts : ∀i, i<core+halo → 71≤(cfg i).ppriv ∧ (cfg i).ppriv≤(cfg i).pcut ∧ (cfg i).pcut≤(cfg i).pmed
  split : ∀i, i<core+halo → ∀e∈largeEntries (activeBase ps (windowH base (core+halo) limit)),
    segmentByte base i≤(cfg i).splitByte e.value ∧ (cfg i).splitByte e.value≤endByte (segmentByte base i)
  schedule : ∀i, i<core+halo → ValidSchedule (cfg i) (activeBase ps (windowH base (core+halo) limit)) (segmentByte base i)

theorem runPhase1_segments (ps : List Nat) (cover base core halo limit : Nat) (cfg : Nat → Config)
    (gapCap : Nat) (h : Inputs ps cover base core halo limit cfg) :
    (runPhase1 ps base core halo limit cfg gapCap).segments=intervalSegments base 0 (core+halo) limit :=
  rawSegments_exact ps cover base (core+halo) limit cfg h.baseExact h.rootCovered h.geometry h.cuts h.split h.schedule

theorem prefix_geometry (base core halo limit : Nat) (h : Geometry base (core+halo) limit) :
    30*segmentByte base (core-1)<limit ∨ core=0 := by
  by_cases hc : core=0
  · exact Or.inr hc
  · left
    have hlast := h.lastStart
    have hm := Nat.mul_le_mul_left 65536 (show core-1≤core+halo-1 by omega)
    unfold segmentByte at *
    omega

theorem runPhase1_core_count (ps : List Nat) (cover base core halo limit : Nat) (cfg : Nat → Config)
    (gapCap : Nat) (h : Inputs ps cover base core halo limit cfg) :
    (runPhase1 ps base core halo limit cfg gapCap).corePrimes=
      (primeInterval (30*base) (windowH base core limit)).length := by
  rw [(runPhase1_metadata ps base core halo limit cfg gapCap).2.1,runPhase1_segments ps cover base core halo limit cfg gapCap h,
    intervalSegments_take base 0 (core+halo) limit core (by omega),
    intervalSegments_exact base 0 core limit (by simpa using prefix_geometry base core halo limit h.geometry)]
  simp only [windowH,segmentByte,Nat.add_zero,Nat.mul_zero,Nat.zero_add]

theorem runPhase1_halo_count (ps : List Nat) (cover base core halo limit : Nat) (cfg : Nat → Config)
    (gapCap : Nat) (h : Inputs ps cover base core halo limit cfg) :
    (runPhase1 ps base core halo limit cfg gapCap).haloPrimes=
      (primeInterval (windowH base core limit) (windowH base (core+halo) limit)).length := by
  rw [(runPhase1_metadata ps base core halo limit cfg gapCap).2.2,runPhase1_segments ps cover base core halo limit cfg gapCap h,
    intervalSegments_drop base 0 (core+halo) limit core (by omega)]
  simp only [Nat.zero_add,show core+halo-core=halo by omega]
  by_cases hh : halo=0
  · subst halo
    simp only [intervalSegments,List.range_zero,List.map_nil,flatten,windowH,Nat.add_zero]
    rw [primeInterval_empty _ _ (Nat.le_refl _)]
  · have hlast := h.geometry.lastStart
    have hm := Nat.mul_le_mul_left 65536 (show core≤core+halo-1 by omega)
    have hc : 30*segmentByte base core<limit := by unfold segmentByte at *;omega
    have hs : 30*segmentByte base (core+halo-1)<limit ∨ halo=0 := Or.inl hlast
    rw [intervalSegments_exact base core halo limit hs]
    unfold windowH
    rw [Nat.min_eq_right (Nat.le_of_lt hc)]

theorem runPhase1_counts_sum (ps : List Nat) (base core halo limit : Nat) (cfg : Nat → Config) (gapCap : Nat) :
    let r:=runPhase1 ps base core halo limit cfg gapCap
    r.corePrimes+r.haloPrimes=r.primeList.length := by
  have hh := runPhase1_metadata ps base core halo limit cfg gapCap
  have he := congrArg List.length (flatten_append
    ((runPhase1 ps base core halo limit cfg gapCap).segments.take core)
    ((runPhase1 ps base core halo limit cfg gapCap).segments.drop core))
  rw [List.take_append_drop,List.length_append] at he
  change _+_=(flatten _).length
  rw [hh.2.1,hh.2.2]
  exact he.symm

theorem runPhase1_core_gap_count (ps : List Nat) (base core halo limit : Nat) (cfg : Nat → Config) (gapCap : Nat) :
    let r:=runPhase1 ps base core halo limit cfg gapCap
    r.coreGaps=(if 0<halo ∧ 0<r.haloPrimes then r.corePrimes else r.corePrimes-1) := by
  have hh (c h : Nat) : coreGapCount (decide (0<halo)) c h=(if 0<halo ∧ 0<h then c else c-1) := by
    by_cases h1 : 0<halo <;> by_cases h2 : 0<h <;> simp [coreGapCount,h1,h2]
  exact hh _ _


theorem takeWhile_sorted_filter (ps : List Nat) (root : Nat) (hs : ps.Pairwise (·<·)) :
    ps.takeWhile (fun p => p≤root)=ps.filter (fun p => p≤root) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hh := List.pairwise_cons.mp hs
    by_cases hp : p≤root
    · simp [hp,ih hh.2]
    · have hf : ps.filter (fun p => p≤root)=[] := by
        apply List.filter_eq_nil_iff.mpr
        intro q hq
        have hlt := hh.1 q hq
        simp only [decide_eq_true_eq]
        omega
      simp [hp,hf]

theorem primesBelow_prefix3 (cover : Nat) (hc : 6≤cover) :
    primesBelow cover=[2,3,5]++entryPrimes (primesBelow cover) := by
  have hsmall : primeInterval 0 6=[2,3,5] := by decide
  have hs := primeInterval_split 0 6 cover (by decide) hc
  rw [hsmall,primeInterval_zero] at hs
  have he : entryPrimes (primesBelow cover)=primeInterval 6 cover := by
    rw [entryPrimes,←hs,List.filter_append]
    simp only [List.filter_cons,show ¬5<2 by decide,show ¬5<3 by decide,show ¬5<5 by decide,
      decide_false,ite_false,List.filter_nil,List.nil_append]
    apply List.filter_eq_self.mpr
    intro p hp
    have hm := (primeInterval_mem 6 cover p).mp hp
    exact decide_eq_true (by omega)
  rw [he]
  exact hs.symm

theorem activePrimeEnd_exact (ps : List Nat) (cover H : Nat) (hps : ps=primesBelow cover)
    (hc : 6≤cover) (hH : 49<H) (hr : 5≤activeRoot H) :
    activePrimeEnd ps H=((entryPrimes ps).filter (fun p => p≤activeRoot H)).length := by
  have hp := primesBelow_prefix3 cover hc
  rw [←hps] at hp
  have hs : ps.Pairwise (·<·) := hps ▸ primesBelow_ordered cover
  have htake := takeWhile_sorted_filter ps (activeRoot H) hs
  have hfilter : ps.filter (fun p => p≤activeRoot H)=
      [2,3,5]++(entryPrimes ps).filter (fun p => p≤activeRoot H) := by
    calc
      ps.filter (fun p => p≤activeRoot H)=([2,3,5]++entryPrimes ps).filter (fun p => p≤activeRoot H) :=
        congrArg (List.filter (fun p => p≤activeRoot H)) hp
      _ = _ := by simp [List.filter_append,show 2≤activeRoot H by omega,show 3≤activeRoot H by omega,hr]
  unfold activePrimeEnd upperBoundPos
  rw [ite_eq_right (by omega),htake,hfilter]
  simp only [List.length_append,List.length_cons,List.length_nil]
  split <;> omega

theorem active_entry_prefix (ps : List Nat) (cover H : Nat) (hps : ps=primesBelow cover)
    (hc : 6≤cover) (hH : 49<H) (hr : 5≤activeRoot H) :
    (entryPrimes ps).take (activePrimeEnd ps H)=entryPrimes (activeBase ps H) := by
  rw [activePrimeEnd_exact ps cover H hps hc hH hr]
  have hs : (entryPrimes ps).Pairwise (·<·) := List.Pairwise.filter _ (hps ▸ primesBelow_ordered cover)
  have ht := takeWhile_sorted_filter (entryPrimes ps) (activeRoot H) hs
  have hprefix := List.prefix_iff_eq_take.mp (List.takeWhile_prefix (l:=entryPrimes ps) (fun p => p≤activeRoot H))
  rw [←ht,←hprefix,ht]
  simp only [entryPrimes,activeBase,List.filter_filter]
  apply List.filter_congr
  intro p hp
  simp only [Bool.and_comm]

theorem contiguous_tier_partition (entries : List Nat) (a b : Nat) (hab : a≤b) :
    (entries.filter (fun p => p≤a) ++ entries.filter (fun p => a<p ∧ p≤b) ++ entries.filter (fun p => b<p)).Perm entries := by
  have h1 := List.filter_append_perm (fun p => decide (p≤a)) entries
  have h2 := List.filter_append_perm (fun p => decide (p≤b)) (entries.filter (fun p => a<p))
  have hf1 : ((entries.filter (fun p => a<p)).filter (fun p => p≤b))=entries.filter (fun p => a<p ∧ p≤b) := by
    simp only [List.filter_filter]
    apply List.filter_congr
    intro p hp
    simp [Bool.and_comm]
  have hf2 : ((entries.filter (fun p => a<p)).filter (fun p => !decide (p≤b)))=entries.filter (fun p => b<p) := by
    simp only [List.filter_filter]
    apply List.filter_congr
    intro p hp
    by_cases hb : b<p
    · simp [hb,show a<p by omega,show ¬p≤b by omega]
    · by_cases ha : a<p <;> simp [ha,hb,show p≤b by omega]
  rw [hf1,hf2] at h2
  have hf3 : entries.filter (fun p => !decide (p≤a))=entries.filter (fun p => a<p) := by
    apply List.filter_congr
    intro p hp
    by_cases ha : a<p <;> simp [ha,show (p≤a) ↔ ¬a<p by omega]
  rw [hf3] at h1
  simpa only [List.append_assoc] using (h2.append_left (entries.filter (fun p => p≤a))).trans h1


theorem sourceSegment_count_bound (ps : List Nat) (base limit : Nat) (cfg : Config) :
    (sourceSegment ps base limit cfg).length≤524288 := by
  unfold sourceSegment
  rw [flatten_length]
  simp only [sourceSegmentLists,List.map_map,Function.comp_def]
  have hh := sum_map_le (List.range 256)
    (fun t => (threadPrimes (30*base+7680*t) (fun w => clippedMemory cfg ps base limit (65*t+w))).length)
    (fun _ => 2048) (by intro t ht;exact threadPrimes_capacity _ _)
  have hc : ((List.range 256).map (fun _ => 2048)).sum=524288 := by decide
  exact Nat.le_trans hh (Nat.le_of_eq hc)

theorem maximumCount_bound (chunks : List (List Nat)) (hn : ∀ps∈chunks, ps.length≤524288) : maximumCount chunks≤524288 := by
  induction chunks with
  | nil => simp [maximumCount]
  | cons ps rest ih =>
    have hhead := hn ps (by simp)
    have htail := ih (fun xs hx => hn xs (by simp [hx]))
    unfold maximumCount
    omega

theorem runPhase1_maximum_count (ps : List Nat) (base core halo limit : Nat) (cfg : Nat → Config) (gapCap : Nat) :
    maximumCount (runPhase1 ps base core halo limit cfg gapCap).segments≤524288 := by
  apply maximumCount_bound
  intro xs hx
  change xs∈rawSegments _ base (core+halo) _ _ at hx
  rcases List.mem_map.mp hx with ⟨i,hi,he⟩
  subst xs
  exact sourceSegment_count_bound _ _ _ _

theorem gap_retry_u32 (required cap : Nat) (hr : required≤524288) (hc : cap<2^32) :
    retryCapacity required 4096 cap (by decide)<2^32 := by
  rw [retryCapacity]
  split <;> rename_i hs
  · exact hc
  · apply gap_retry_u32 required (growCap 4096 cap) hr
    unfold growCap
    omega
termination_by required-cap
decreasing_by
  have hp := growCap_progress 4096 cap (by decide)
  omega

theorem runPhase1_gap_capacity_u32 (ps : List Nat) (base core halo limit : Nat) (cfg : Nat → Config)
    (gapCap : Nat) (hc : gapCap<2^32) : (runPhase1 ps base core halo limit cfg gapCap).gapCapacity<2^32 :=
  gap_retry_u32 _ _ (runPhase1_maximum_count ps base core halo limit cfg gapCap) hc

theorem reservation_emission_count (cfg : Config) (ps : List Nat) (base : Nat)
    (hs : ValidSchedule cfg ps base) :
    cfg.reservationOrder.flatten.length=(Gilbreath.GpuSieveExecution.bucketPrograms cfg ps base).flatten.length := by
  have hp := hs.2.conserves.flatten
  have hp2 := mapped_rounds_conserve cfg.bufferCap cfg.rounds
  exact ((hp.trans hp2).trans hs.1.conserves).length_eq

theorem source_bucket_count (cfg : Config) (ps : List Nat) (cover base : Nat)
    (hps : ps=primesBelow cover) (hmax : cover≤1000004097) (hcut : 98304≤cfg.pcut)
    (hbase : 30*base≤1000000020000000000)
    (hsplit : ∀e∈largeEntries ps, base≤cfg.splitByte e.value ∧ cfg.splitByte e.value≤endByte base ∧
      30*cfg.splitByte e.value≤1000000020000000000)
    (hschedule : ValidSchedule cfg ps base) : cfg.reservationOrder.flatten.length≤2133342080 := by
  have hpsValid : ∀p∈ps, Prime p ∧ p≤1000004096 := by
    intro p hp
    rw [hps] at hp
    have hh := (mem_primesBelow cover p).mp hp
    exact ⟨hh.2,by omega⟩
  have hn : (ps.filter (fun p => 67<p)).Nodup := List.Pairwise.filter _
    (hps ▸ (primesBelow_ordered cover).imp (by intro a b hab;omega))
  have hN := wheel_list_length (ps.filter (fun p => 67<p)) 1000004096 hn (by
    intro p hp
    have hh := List.mem_filter.mp hp
    have h67 : 67<p := of_decide_eq_true hh.2
    exact ⟨(hpsValid p hh.1).2,prime_eligible p (hpsValid p hh.1).1 (by omega)⟩)
  have hlarge : (largeEntries ps).length≤266667760 := by
    simpa only [largeEntries,List.length_map] using hN
  have hv := largeEntries_valid ps hpsValid
  have hlocal : ∀e∈bucketEntries cfg ps, (tier3Program cfg e base).length≤8 := by
    intro e he
    have hm := List.mem_filter.mp he
    have hpc : cfg.pcut<e.value := of_decide_eq_true hm.2
    have hvalid := hv e hm.1
    have hd : 65536/e.value=0 := Nat.div_eq_of_lt (by omega)
    change 65536/(30*e.pq+residue e.pc.val)=0 at hd
    have hb := intervalTrace_length e.pq e.pc base (endByte base) hvalid.1 hvalid.2 hbase (by unfold endByte;omega)
    have hb' : (intervalTrace e.pq e.pc.val base (endByte base)).length≤8 := by
      simpa only [endByte,Nat.add_sub_cancel_left,hd,Nat.zero_add,Nat.mul_one] using hb
    unfold tier3Program
    split
    · have hs := hsplit e hm.1
      rw [(cyclicTrace_perm e.pq e.pc base _ _ hvalid.1 hvalid.2 hbase hs.2.2 hs.1 hs.2.1).length_eq]
      exact hb'
    · exact hb'
  have hs := sum_map_le (bucketEntries cfg ps) (fun e => (tier3Program cfg e base).length) (fun _ => 8) hlocal
  have hconst : ∀es : List PrimeProgram, (es.map (fun _ => 8)).sum=8*es.length := by
    intro es
    induction es with
    | nil => simp
    | cons e es ih => simp [ih];omega
  rw [hconst] at hs
  have hfilter : (bucketEntries cfg ps).length≤(largeEntries ps).length := List.length_filter_le _ _
  have hcount : (Gilbreath.GpuSieveExecution.bucketPrograms cfg ps base).flatten.length≤2133342080 := by
    simp only [Gilbreath.GpuSieveExecution.bucketPrograms,List.length_flatten,List.map_map,Function.comp_def]
    omega
  rw [reservation_emission_count cfg ps base hschedule]
  exact hcount

theorem bucket_retry_u32 (required cap : Nat) (hr : required≤2133342080) (hc : cap<2^32) :
    retryCapacity required 32768 cap (by decide)<2^32 := by
  rw [retryCapacity]
  split <;> rename_i hs
  · exact hc
  · apply bucket_retry_u32 required (growCap 32768 cap) hr
    exact segment_retry_step_nonwrap required cap hr (by omega)
termination_by required-cap
decreasing_by
  have hp := growCap_progress 32768 cap (by decide)
  omega


theorem preparedConfig_u32 (cfg : Config) (ps : List Nat) (cover base : Nat)
    (hps : ps=primesBelow cover) (hmax : cover≤1000004097) (hcut : 98304≤cfg.pcut)
    (hbase : 30*base≤1000000020000000000)
    (hsplit : ∀e∈largeEntries ps, base≤cfg.splitByte e.value ∧ cfg.splitByte e.value≤endByte base ∧
      30*cfg.splitByte e.value≤1000000020000000000)
    (hschedule : ValidSchedule cfg ps base) (hcap : cfg.bucketCap<2^32) :
    (preparedConfig cfg).bucketCap<2^32 ∧
      (counter32 cfg.reservationOrder 0).toNat=cfg.reservationOrder.flatten.length := by
  have hn := source_bucket_count cfg ps cover base hps hmax hcut hbase hsplit hschedule
  exact ⟨bucket_retry_u32 _ _ hn hcap,production_counter32_exact _ (by omega)⟩

theorem sum_constant (xs : List α) (n : Nat) : (xs.map (fun _ => n)).sum=n*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.mul_add];omega

theorem rawSegments_total_count (ps : List Nat) (base count H : Nat) (cfg : Nat → Config) :
    (flatten (rawSegments ps base count H cfg)).length≤524288*count := by
  rw [flatten_length]
  have hs := sum_map_le (rawSegments ps base count H cfg) List.length (fun _ => 524288) (by
    intro xs hx
    obtain ⟨i,hi,he⟩ := List.mem_map.mp hx
    subst xs
    exact sourceSegment_count_bound _ _ _ _)
  rw [sum_constant] at hs
  simpa only [rawSegments,List.length_map,List.length_range] using hs

theorem runPhase1_total_u64 (ps : List Nat) (base core halo limit : Nat) (cfg : Nat → Config)
    (gapCap : Nat) (hn : core+halo≤8192) :
    let r:=runPhase1 ps base core halo limit cfg gapCap
    r.primeList.length≤2^32 ∧ r.primeList.length+16<2^64 ∧
      r.corePrimes<2^64 ∧ r.haloPrimes<2^64 := by
  have ht := rawSegments_total_count (activeBase ps (windowH base (core+halo) limit)) base (core+halo)
    (windowH base (core+halo) limit) (fun i => preparedConfig (cfg i))
  have hc := runPhase1_counts_sum ps base core halo limit cfg gapCap
  change (runPhase1 ps base core halo limit cfg gapCap).primeList.length≤524288*(core+halo) at ht
  dsimp only at hc ⊢
  omega

theorem runPhase1_runtime_u32 (ps : List Nat) (cover base core halo limit : Nat) (cfg : Nat → Config)
    (gapCap : Nat) (h : Inputs ps cover base core halo limit cfg)
    (hcut : ∀i, i<core+halo → 98304≤(cfg i).pcut)
    (hcap : ∀i, i<core+halo → (cfg i).bucketCap<2^32) (hgap : gapCap<2^32) :
    (runPhase1 ps base core halo limit cfg gapCap).gapCapacity<2^32 ∧
    (∀i, i<core+halo → (preparedConfig (cfg i)).bucketCap<2^32 ∧
      (counter32 (cfg i).reservationOrder 0).toNat=(cfg i).reservationOrder.flatten.length) := by
  refine ⟨runPhase1_gap_capacity_u32 ps base core halo limit cfg gapCap hgap,?_⟩
  intro i hi
  have ha := activeBase_exact ps cover (windowH base (core+halo) limit) h.baseExact h.rootCovered
  have hHbound : windowH base (core+halo) limit≤1000000020000000000 :=
    Nat.le_trans (Nat.min_le_right _ _) h.geometry.endBound
  have hgeom := segment_geometry base (core+halo) limit i h.geometry hi
  apply preparedConfig_u32 (cfg i) (activeBase ps (windowH base (core+halo) limit))
    (activeRoot (windowH base (core+halo) limit)+1) (segmentByte base i) ha (activeRoot_max _ hHbound)
    (hcut i hi) (by omega)
  · intro e he
    have hs := h.split i hi e he
    exact ⟨hs.1,hs.2,by unfold endByte at hs;omega⟩
  · exact h.schedule i hi
  · exact hcap i hi


theorem cutoff_prefix (ps : List Nat) (cover cut : Nat) (hps : ps=primesBelow cover) :
    (entryPrimes ps).take (cutoffEnd ps cut)=(entryPrimes ps).filter (fun p => p≤cut) := by
  have hs : (entryPrimes ps).Pairwise (·<·) := List.Pairwise.filter _ (hps ▸ primesBelow_ordered cover)
  have ht := takeWhile_sorted_filter (entryPrimes ps) cut hs
  have hp := List.prefix_iff_eq_take.mp (List.takeWhile_prefix (l:=entryPrimes ps) (fun p => p≤cut))
  rw [cutoffEnd,upperBoundPos,←hp,ht]

theorem clippedCutoff_prefix (ps : List Nat) (cover H cut : Nat) (hps : ps=primesBelow cover)
    (hc : 6≤cover) (hH : 49<H) (hr : 5≤activeRoot H) :
    (entryPrimes ps).take (clippedCutoff ps H cut)=
      (entryPrimes (activeBase ps H)).filter (fun p => p≤cut) := by
  have hs : (entryPrimes ps).Pairwise (·<·) := List.Pairwise.filter _ (hps ▸ primesBelow_ordered cover)
  have hst : ((entryPrimes ps).take (activePrimeEnd ps H)).Pairwise (·<·) :=
    hs.sublist (List.take_sublist _ _)
  rw [←active_entry_prefix ps cover H hps hc hH hr]
  rw [←takeWhile_sorted_filter _ cut hst,←List.take_takeWhile,takeWhile_sorted_filter _ cut hs]
  rw [←cutoff_prefix ps cover cut hps,List.take_take]
  unfold clippedCutoff
  rw [Nat.min_comm]

theorem activeRoot_ge5 (H : Nat) (hH : 49<H) : 5≤activeRoot H := by
  have hs := Nat.lt_succ_sqrt (H-1)
  change H-1<(activeRoot H+1)*(activeRoot H+1) at hs
  by_cases hr : 5≤activeRoot H
  · exact hr
  · have hm := Nat.mul_le_mul (show activeRoot H+1≤5 by omega) (show activeRoot H+1≤5 by omega)
    omega

theorem runPhase1_active_entries (ps : List Nat) (cover base core halo limit : Nat) (cfg : Nat → Config)
    (h : Inputs ps cover base core halo limit cfg) :
    (entryPrimes ps).take (activePrimeEnd ps (windowH base (core+halo) limit))=
      entryPrimes (primesBelow (activeRoot (windowH base (core+halo) limit)+1)) := by
  have hg := segment_geometry base (core+halo) limit 0 h.geometry h.geometry.positive
  have hH : 49<windowH base (core+halo) limit := by unfold segmentByte at hg;omega
  have hr := activeRoot_ge5 _ hH
  rw [active_entry_prefix ps cover _ h.baseExact (by have hh:=h.rootCovered;omega) hH hr,
    activeBase_exact ps cover _ h.baseExact h.rootCovered]

/-- All output correspondences are consequences of source execution and checked
guards; the only remaining execution premise is the explicit segment scheduler. -/
theorem runPhase1_success (ps : List Nat) (cover base core halo limit : Nat) (cfg : Nat → Config)
    (gapCap : Nat) (h : Inputs ps cover base core halo limit cfg)
    (hflags : (runPhase1 ps base core halo limit cfg gapCap).flags=false) :
    let r:=runPhase1 ps base core halo limit cfg gapCap
    r.primeList=primeInterval (30*base) (windowH base (core+halo) limit) ∧
    r.flatGaps=halfGaps (primeInterval (30*base) (windowH base (core+halo) limit)) ∧
    r.corePrimes=(primeInterval (30*base) (windowH base core limit)).length ∧
    r.haloPrimes=(primeInterval (windowH base core limit) (windowH base (core+halo) limit)).length ∧
    (∀g∈r.flatGaps, 0<g ∧ g≤2048) := by
  have hp := runPhase1_primes ps cover base core halo limit cfg gapCap h.baseExact h.rootCovered h.geometry h.cuts h.split h.schedule
  have hg := runPhase1_flatGaps ps base core halo limit cfg gapCap hflags
  rw [hp] at hg
  exact ⟨hp,hg,runPhase1_core_count ps cover base core halo limit cfg gapCap h,
    runPhase1_halo_count ps cover base core halo limit cfg gapCap h,
    runPhase1_cast_bounds ps base core halo limit cfg gapCap hflags⟩

theorem runPhase1_input_bound (ps : List Nat) (base core halo limit : Nat) (cfg : Nat → Config)
    (gapCap : Nat) (hflags : (runPhase1 ps base core halo limit cfg gapCap).flags=false) :
    ∀i, i<(runPhase1 ps base core halo limit cfg gapCap).flatGaps.length →
      ((runPhase1 ps base core halo limit cfg gapCap).flatGaps[i]!)≤2048 := by
  intro i hi
  have hm : ((runPhase1 ps base core halo limit cfg gapCap).flatGaps[i]!)∈
      (runPhase1 ps base core halo limit cfg gapCap).flatGaps := by
    rw [getElem!_pos _ i hi]
    exact List.getElem_mem hi
  exact (runPhase1_cast_bounds ps base core halo limit cfg gapCap hflags _ hm).2


/-- The earlier coarse-capacity host retry uses its separate131072 bump. -/
theorem coarse_retry_u32 (required cap : Nat) (hr : required≤2468886648) (hc : cap<2^32) :
    retryCapacity required 131072 cap (by decide)<2^32 := by
  rw [retryCapacity]
  split <;> rename_i hs
  · exact hc
  · apply coarse_retry_u32 required (growCap 131072 cap) hr
    exact coarse_retry_step_nonwrap required cap hr (by omega)
termination_by required-cap
decreasing_by
  have hp := growCap_progress 131072 cap (by decide)
  omega

def ensureFlatCapacity (need old : Nat) : Nat := if need≤old then old else need+need/4+65536

theorem ensureFlatCapacity_exact (need old : Nat) : need≤ensureFlatCapacity need old := by
  unfold ensureFlatCapacity
  split <;> omega

theorem ensureFlatCapacity_u64 (need old : Nat) (hn : need≤2^32+16) (ho : old<2^64) :
    ensureFlatCapacity need old<2^64 := by
  unfold ensureFlatCapacity
  split <;> omega

/-- Source return-slot provenance is per actual element, with the exact guard
and narrowing equality attached before any uint16 cast is accepted. -/
theorem checkedFrom_cast_exact (prev : Option Nat) (ps : List Nat)
    (h : overflow prev ps=false) :
    ∀g∈checkedFrom prev ps, 0<g ∧ g≤2048 ∧ (BitVec.ofNat 16 g).toNat=g := by
  rw [checkedFrom_exact prev ps h]
  intro g hg
  have hb := emitted_bounds prev ps ((overflow_false_iff prev ps).mp h) g hg
  refine ⟨hb.1,hb.2,?_⟩
  simp only [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)


theorem preparedConfig_id_of_capacity (cfg : Config) (hc : cfg.reservationOrder.flatten.length≤cfg.bucketCap) :
    preparedConfig cfg=cfg := by
  have he : retryCapacity cfg.reservationOrder.flatten.length 32768 cfg.bucketCap (by decide)=cfg.bucketCap := by
    rw [retryCapacity]
    simp only [hc,ite_true]
  unfold preparedConfig
  rw [he]

def commonBucketConfig (cfg : Nat → Config) (count initialCap : Nat) (i : Nat) : Config :=
  let required:=maximumCount ((List.range count).map (fun j => (cfg j).reservationOrder.flatten))
  let capacity:=retryCapacity required 32768 initialCap (by decide)
  {(cfg i) with bucketCap:=capacity}

theorem commonBucketConfig_capacity (cfg : Nat → Config) (count initialCap i : Nat) (hi : i<count) :
    (commonBucketConfig cfg count initialCap i).reservationOrder.flatten.length≤
      (commonBucketConfig cfg count initialCap i).bucketCap := by
  have hm := maximumCount_member ((List.range count).map (fun j => (cfg j).reservationOrder.flatten))
    (cfg i).reservationOrder.flatten (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
  exact Nat.le_trans hm (retryCapacity_sufficient _ 32768 initialCap (by decide))

theorem commonBucketConfig_success (cfg : Nat → Config) (count initialCap i : Nat) (hi : i<count) :
    preparedConfig (commonBucketConfig cfg count initialCap i)=commonBucketConfig cfg count initialCap i ∧
    (bucketResult (commonBucketConfig cfg count initialCap i)).overflow=false := by
  have hc := commonBucketConfig_capacity cfg count initialCap i hi
  refine ⟨preparedConfig_id_of_capacity _ hc,?_⟩
  apply reserveBatches_safe
  · rfl
  · change 0+(commonBucketConfig cfg count initialCap i).reservationOrder.flatten.length≤_
    simpa only [Nat.zero_add] using hc

end Gilbreath.Phase1Host
