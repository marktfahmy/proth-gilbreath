import Gilbreath.WorkDistribution
import Gilbreath.Phase1Host

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Gilbreath.ScatterProjection
open Gilbreath.Wheel Gilbreath.Phase1 Gilbreath.Phase1.Buckets

/-- Hit decoding is the wheel's ordered multiplier enumeration. -/
theorem decode_lt_iff (h k : Nat) : decodeHit h<decodeHit k ↔ h<k := by
  change multiplier h<multiplier k ↔ h<k
  constructor
  · intro hh
    by_cases hk : h<k
    · exact hk
    · have hm := multiplier_mono (show k≤h by omega)
      omega
  · exact multiplier_strict_mono

theorem scalarTrace_sorted (pq : Nat) (pc : Fin 8) (finish fuel start : Nat)
    (hp : 0<30*pq+residue pc.val) :
    (scalarTrace pq pc.val finish fuel (stateAt (30*pq+residue pc.val) start)).Pairwise (·<·) := by
  induction fuel generalizing start with
  | zero => simp [scalarTrace]
  | succ fuel ih =>
    simp only [scalarTrace]
    split
    · rw [scalarStep_stateAt,List.pairwise_cons]
      refine ⟨?_,ih _⟩
      intro h hh
      obtain ⟨k,_,_,he⟩ := (mem_scalarTrace pq pc finish fuel (start+1) h).mp hh
      rw [he,←decode_lt_iff,decode_hit_stateAt,decode_hit_stateAt]
      exact Nat.mul_lt_mul_of_pos_left (multiplier_strict_mono (by omega)) hp
    · simp

theorem intervalTrace_sorted (pq : Nat) (pc : Fin 8) (lo hi : Nat)
    (hp : 71≤30*pq+residue pc.val) (hpmax : 30*pq+residue pc.val≤1000004096)
    (hlo : 30*lo≤1000000020000000000) :
    (intervalTrace pq pc.val lo hi).Pairwise (·<·) := by
  unfold intervalTrace
  rw [initialState_eq_stateAt _ _ hp hpmax hlo]
  exact scalarTrace_sorted pq pc hi _ _ (by omega)

theorem intervalTrace_hit_bounds (pq : Nat) (pc : Fin 8) (lo hi h : Nat)
    (hp : 71≤30*pq+residue pc.val) (hpmax : 30*pq+residue pc.val≤1000004096)
    (hlo : 30*lo≤1000000020000000000) (hh : h∈intervalTrace pq pc.val lo hi) :
    lo≤h/8 ∧ h/8<hi := by
  have he := (intervalTrace_complete pq pc lo hi (decodeHit h) hp hpmax hlo).mp
    (List.mem_map.mpr ⟨h,hh,rfl⟩)
  obtain ⟨q,_,_,hl,_,hhi⟩ := he
  have hd1 := decodeHit_threshold h lo
  have hd2 := decodeHit_threshold h hi
  omega

theorem restrict_interval_before (pq : Nat) (pc : Fin 8) (base finish lo hi : Nat)
    (hp : 71≤30*pq+residue pc.val) (hpmax : 30*pq+residue pc.val≤1000004096)
    (hbase : 30*base≤1000000020000000000) (hb : hi≤base) :
    restrictHits lo hi (intervalTrace pq pc.val base finish)=[] := by
  apply List.filter_eq_nil_iff.mpr
  intro h hh
  have hs := intervalTrace_hit_bounds pq pc base finish h hp hpmax hbase hh
  simp only [decide_eq_true_eq]
  omega

theorem restrict_interval_after (pq : Nat) (pc : Fin 8) (base finish lo hi : Nat)
    (hp : 71≤30*pq+residue pc.val) (hpmax : 30*pq+residue pc.val≤1000004096)
    (hbase : 30*base≤1000000020000000000) (hb : finish≤lo) :
    restrictHits lo hi (intervalTrace pq pc.val base finish)=[] := by
  apply List.filter_eq_nil_iff.mpr
  intro h hh
  have hs := intervalTrace_hit_bounds pq pc base finish h hp hpmax hbase hh
  simp only [decide_eq_true_eq]
  omega

/-- A source split aligned at a fine/coarse boundary cannot cut inside the
segment. Its filtered cyclic program is ascending, not an arbitrary permutation. -/
theorem restrict_cyclic_sorted (pq : Nat) (pc : Fin 8) (base split finish lo hi : Nat)
    (hp : 71≤30*pq+residue pc.val) (hpmax : 30*pq+residue pc.val≤1000004096)
    (hbase : 30*base≤1000000020000000000) (hsplit : 30*split≤1000000020000000000)
    (hside : hi≤split ∨ split≤lo) :
    (restrictHits lo hi (cyclicTrace pq pc.val base split finish)).Pairwise (·<·) := by
  unfold restrictHits cyclicTrace
  rw [List.filter_append]
  rcases hside with h | h
  · have he := restrict_interval_before pq pc split finish lo hi hp hpmax hsplit h
    change (restrictHits lo hi (intervalTrace pq pc.val split finish) ++
      restrictHits lo hi (intervalTrace pq pc.val base split)).Pairwise (·<·)
    rw [he,List.nil_append]
    exact (intervalTrace_sorted pq pc base split hp hpmax hbase).filter _
  · have he := restrict_interval_after pq pc base split lo hi hp hpmax hbase h
    change (restrictHits lo hi (intervalTrace pq pc.val split finish) ++
      restrictHits lo hi (intervalTrace pq pc.val base split)).Pairwise (·<·)
    rw [he,List.append_nil]
    exact (intervalTrace_sorted pq pc split finish hp hpmax hsplit).filter _

/-- The exact list adapter for medium/mid source emitters. -/
theorem restrict_cyclic_exact (pq : Nat) (pc : Fin 8) (base split finish lo hi : Nat)
    (hp : 71≤30*pq+residue pc.val) (hpmax : 30*pq+residue pc.val≤1000004096)
    (hbase : 30*base≤1000000020000000000) (hsplit : 30*split≤1000000020000000000)
    (hlo : 30*lo≤1000000020000000000) (hbs : base≤split) (hsf : split≤finish)
    (hbl : base≤lo) (hlh : lo≤hi) (hhf : hi≤finish) (hside : hi≤split ∨ split≤lo) :
    restrictHits lo hi (cyclicTrace pq pc.val base split finish)=intervalTrace pq pc.val lo hi := by
  exact (restrict_cyclic_perm pq pc base split finish lo hi hp hpmax hbase hsplit hlo
    hbs hsf hbl hlh hhf).eq_of_pairwise (by intro a b _ _ hab hba; omega)
      (restrict_cyclic_sorted pq pc base split finish lo hi hp hpmax hbase hsplit hside)
      (intervalTrace_sorted pq pc lo hi hp hpmax hlo)

/-- Actual medium fine split and mid coarse split are multiples of65536 bytes. -/
theorem aligned_split_side (segment split : Nat) :
    (segment+1)*65536≤split*65536 ∨ split*65536≤segment*65536 := by omega

/-- Coarse and fine record encoding transports the original absolute hit exactly. -/
def recordFor (finePerCoarse relativeByte bit : Nat) : Nat :=
  packRecord ((relativeByte/65536)%finePerCoarse) (relativeByte%65536) bit

def recordHit (record : Nat) : Nat := record &&& 0x7FFFF

theorem recordHit_exact (F r bit : Nat) (hb : bit<8) :
    recordHit (recordFor F r bit)=8*(r%65536)+bit := by
  unfold recordHit recordFor
  change packRecord ((r/65536)%F) (r%65536) bit &&& (2^19-1)=_
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact (unpackRecord_exact _ _ _ (Nat.mod_lt _ (by decide)) hb).2.1

theorem recordFine_exact (F r bit : Nat) (hb : bit<8) :
    recordFor F r bit >>> 19=(r/65536)%F := by
  rw [Nat.shiftRight_eq_div_pow]
  exact (unpackRecord_exact _ _ _ (Nat.mod_lt _ (by decide)) hb).1

theorem recordFor_u32 (F r bit : Nat) (hF : F=64 ∨ F=128) (hb : bit<8) :
    recordFor F r bit<2^32 := by
  apply packRecord_u32
  · rcases hF with rfl|rfl <;> omega
  · exact Nat.mod_lt _ (by decide)
  · exact hb

theorem record_global_segment (F r : Nat) (hF : F=64 ∨ F=128) :
    (r/(65536*F))*F+(r/65536)%F=r/65536 := by
  rcases hF with rfl|rfl <;> omega

theorem local_hit_translation (base r bit : Nat) (hb : bit<8) :
    (8*(base+r)+bit)-8*(base+(r/65536)*65536)=8*(r%65536)+bit := by omega

theorem fine_transport_exact (base F r bit : Nat) (hF : F=64 ∨ F=128) (hb : bit<8) :
    let coarse:=r/(65536*F)
    let fine:=(recordFor F r bit) >>> 19
    let segment:=coarse*F+fine
    recordHit (recordFor F r bit)=(8*(base+r)+bit)-8*(base+segment*65536) := by
  dsimp only
  rw [recordFine_exact F r bit hb,record_global_segment F r hF,local_hit_translation base r bit hb,
    recordHit_exact F r bit hb]

theorem intervalTrace_empty (pq : Nat) (pc : Fin 8) (lo hi : Nat)
    (hp : 71≤30*pq+residue pc.val) (hpmax : 30*pq+residue pc.val≤1000004096)
    (hlo : 30*lo≤1000000020000000000) (hb : hi≤lo) : intervalTrace pq pc.val lo hi=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro h hh
  have he := intervalTrace_hit_bounds pq pc lo hi h hp hpmax hlo hh
  omega

theorem restrict_scalar_exact (pq : Nat) (pc : Fin 8) (base finish lo hi : Nat)
    (hp : 71≤30*pq+residue pc.val) (hpmax : 30*pq+residue pc.val≤1000004096)
    (hbase : 30*base≤1000000020000000000) (hlo : 30*lo≤1000000020000000000)
    (hbl : base≤lo) (hlh : lo≤hi) (hhf : hi≤finish) :
    restrictHits lo hi (intervalTrace pq pc.val base finish)=intervalTrace pq pc.val lo hi := by
  have he := restrict_cyclic_exact pq pc base base finish lo hi hp hpmax hbase hbase hlo
    (Nat.le_refl _) (by omega) hbl hlh hhf (Or.inr hbl)
  simpa only [cyclicTrace,intervalTrace_empty pq pc base base hp hpmax hbase (Nat.le_refl _),List.append_nil] using he

def canonicalConfig (cfg : Gilbreath.GpuSieveExecution.Config) (base : Nat) : Gilbreath.GpuSieveExecution.Config :=
  {cfg with splitByte:=fun _=>base}

theorem canonicalProgram_exact (cfg : Gilbreath.GpuSieveExecution.Config) (e : PrimeProgram) (base : Nat)
    (hp : 71≤e.value) (hpmax : e.value≤1000004096) (hbase : 30*base≤1000000020000000000) :
    Gilbreath.GpuSieveExecution.tier3Program (canonicalConfig cfg base) e base=
      intervalTrace e.pq e.pc.val base (base+65536) := by
  unfold Gilbreath.GpuSieveExecution.tier3Program canonicalConfig
  split
  · simp only [cyclicTrace,intervalTrace_empty e.pq e.pc base base hp hpmax hbase (Nat.le_refl _),List.append_nil]
    rfl
  · rfl

def mediumSplit (nFine tid : Nat) : Nat :=
  (if 1<nFine then tid%nFine else 0)*65536

theorem mediumSplit_bounds (nFine tid : Nat) (hn : 0<nFine) :
    mediumSplit nFine tid<nFine*65536 := by
  unfold mediumSplit
  split
  · have hh := Nat.mod_lt tid hn
    omega
  · omega

def midSplit (total F tid : Nat) : Nat :=
  let coarse := (total+F-1)/F
  (if 1<coarse then tid%coarse else 0)*F*65536

theorem midSplit_bounds (total F tid : Nat) (hF : F=64 ∨ F=128) (ht : 0<total) :
    midSplit total F tid<total*65536 := by
  have hn : 0<(total+F-1)/F := by rcases hF with rfl|rfl <;> omega
  have hm := Nat.mod_lt tid hn
  unfold midSplit
  dsimp only
  apply Nat.mul_lt_mul_of_pos_right _ (by omega : 0<65536)
  split <;> rcases hF with rfl|rfl <;> omega

theorem source_split_segment_side (base segment splitSegments : Nat) :
    base+(segment+1)*65536≤base+splitSegments*65536 ∨
      base+splitSegments*65536≤base+segment*65536 := by omega

/-- Round logs are grown by actual pushes, retaining every record and allowing
any interleaving of CTA/round labels. Empty label gaps contribute no records. -/
def pushRound (label record : Nat) : List (List Nat) → List (List Nat)
  | [] => if label=0 then [[record]] else []::pushRound (label-1) record []
  | round::rest => if label=0 then (round++[record])::rest else round::pushRound (label-1) record rest
termination_by label
decreasing_by all_goals omega

theorem pushRound_conserves (label record : Nat) (rounds : List (List Nat)) :
    (pushRound label record rounds).flatten.Perm (rounds.flatten++[record]) := by
  induction label generalizing rounds with
  | zero =>
    cases rounds with
    | nil => rw [pushRound]; simp
    | cons round rest =>
      rw [pushRound]
      simp only [ite_true,List.flatten_cons]
      have hp : ([record]++rest.flatten).Perm (rest.flatten++[record]) := List.perm_append_comm
      have hh := hp.append_left round
      simpa only [List.append_assoc,List.singleton_append] using hh
  | succ label ih =>
    cases rounds with
    | nil =>
      rw [pushRound]
      simpa only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,List.flatten_cons,List.nil_append] using ih []
    | cons round rest =>
      rw [pushRound]
      simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,List.flatten_cons]
      simpa only [List.append_assoc] using (ih rest).append_left round

def groupTagged : List (Nat × Nat) → List (List Nat) → List (List Nat)
  | [],rounds => rounds
  | (label,record)::rest,rounds => groupTagged rest (pushRound label record rounds)

theorem groupTagged_conserves (events : List (Nat × Nat)) (rounds : List (List Nat)) :
    (groupTagged events rounds).flatten.Perm (rounds.flatten++events.map Prod.snd) := by
  induction events generalizing rounds with
  | nil => simp [groupTagged]
  | cons e rest ih =>
    apply (ih (pushRound e.1 e.2 rounds)).trans
    have hp := (pushRound_conserves e.1 e.2 rounds).append_right (rest.map Prod.snd)
    simpa only [List.map_cons,List.singleton_append,List.append_assoc] using hp

def tagEvents (labels : Nat → Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | h::rest => (labels 0,h)::tagEvents (fun i=>labels (i+1)) rest

theorem tagEvents_values (labels : Nat → Nat) (events : List Nat) :
    (tagEvents labels events).map Prod.snd=events := by
  induction events generalizing labels with
  | nil => rfl
  | cons h rest ih => simp [tagEvents,ih]

/-- Actual push records grouped by their physical CTA/flush-round labels. -/
def groupedRounds (labels : Nat → Nat) (events : List Nat) : List (List Nat) :=
  groupTagged (tagEvents labels events) []

theorem groupedRounds_conserves (labels : Nat → Nat) (events : List Nat) :
    (groupedRounds labels events).flatten.Perm events := by
  have hh := groupTagged_conserves (tagEvents labels events) []
  simpa only [groupedRounds,List.flatten_nil,List.nil_append,tagEvents_values] using hh

open Gilbreath.WorkDistribution

def emissionChoices (programs : List (List Nat)) (ctas : Nat) (actions : List Action) : List Nat :=
  kernelChoices programs.length ctas actions (freshKernel (fun i=>programs[i]!))

def sourceEvents (programs : List (List Nat)) (ctas : Nat) (actions : List Action) : List Nat :=
  (emitRun (emissionChoices programs ctas actions) programs).2

def actualRounds (programs : List (List Nat)) (ctas : Nat) (actions : List Action) (labels : Nat → Nat) : List (List Nat) :=
  groupedRounds labels (sourceEvents programs ctas actions)

def reservationEvents (bufCap : Nat) (rounds : List (List Nat)) (actions : List FlushAction) : List (List Nat) :=
  (emitRun (flushChoices actions) (rounds.map (roundBatches bufCap))).2

def stageOutput (programs : List (List Nat)) (ctas : Nat) (actions : List Action)
    (labels : Nat → Nat) (bufCap bump initialCap : Nat) (hb : 1≤bump) (flushes : List FlushAction) : Global Nat :=
  let rounds := actualRounds programs ctas actions labels
  let events := reservationEvents bufCap rounds flushes
  reserveBatches (retryCapacity events.flatten.length bump initialCap hb) events ⟨0,[],false⟩

theorem stageOutput_success (programs : List (List Nat)) (ctas : Nat) (actions : List Action)
    (labels : Nat → Nat) (bufCap bump initialCap : Nat) (hb : 1≤bump) (flushes : List FlushAction) :
    (stageOutput programs ctas actions labels bufCap bump initialCap hb flushes).overflow=false := by
  apply reserveBatches_safe
  · rfl
  · change 0+_≤retryCapacity _ bump initialCap hb
    simpa only [Nat.zero_add] using retryCapacity_sufficient _ _ _ hb

/-- Zero lost records from source work/phase completion, independently labeled
CTA rounds, actual buffer fallback/flush, atomic ordering and reset/retry. -/
theorem completed_stage_conserves (programs : List (List Nat)) (ctas : Nat) (actions : List Action)
    (labels : Nat → Nat) (bufCap bump initialCap : Nat) (hb : 1≤bump) (flushes : List FlushAction)
    (hc : 0<ctas)
    (hd : ∀actor,actor<ctas → actor∈(kernelRun programs.length ctas actions
      (freshKernel (fun i=>programs[i]!))).claims.halted)
    (hf : ∀round,round<(actualRounds programs ctas actions labels).length →
      round∈(flushRun flushes ⟨(actualRounds programs ctas actions labels).map (roundBatches bufCap),[]⟩).finished) :
    (stageOutput programs ctas actions labels bufCap bump initialCap hb flushes).written.Perm programs.flatten := by
  have he := completed_kernel_interleaving programs.length ctas actions (fun i=>programs[i]!) hc hd
  rw [functionQueues_list] at he
  have hh : Interleaves programs (sourceEvents programs ctas actions) := he
  have hp := groupedRounds_conserves labels (sourceEvents programs ctas actions)
  have hr := completed_flush_interleaving flushes ((actualRounds programs ctas actions labels).map (roundBatches bufCap)) (by simpa only [List.length_map] using hf)
  have hs := stageOutput_success programs ctas actions labels bufCap bump initialCap hb flushes
  have hw := buffer_pipeline_exact bufCap
    (retryCapacity (reservationEvents bufCap (actualRounds programs ctas actions labels) flushes).flatten.length bump initialCap hb)
    (actualRounds programs ctas actions labels)
    (reservationEvents bufCap (actualRounds programs ctas actions labels) flushes) hr hs
  exact (hw.trans hp).trans hh.conserves

/-- Filtering/packing is itself an execution projection of arbitrary completed
interleavings, not an assumed per-bucket correct program. -/
theorem Interleaves.filterMap {programs : List (List α)} {events : List α}
    (h : Interleaves programs events) (project : α → Option β) :
    Interleaves (programs.map (fun p=>p.filterMap project)) (events.filterMap project) := by
  induction h with
  | done n => simpa using Interleaves.done (α:=β) n
  | step before after a tail rest hs ih =>
    cases he : project a with
    | none => simpa only [List.map_append,List.map_cons,List.filterMap_cons,he] using ih
    | some b =>
      simp only [List.map_append,List.map_cons] at ih
      simp only [List.map_append,List.map_cons,List.filterMap_cons,he]
      exact Interleaves.step (before.map (fun p=>p.filterMap project))
        (after.map (fun p=>p.filterMap project)) b (tail.filterMap project) (rest.filterMap project) ih

def segmentProjection (lo hi : Nat) (h : Nat) : Option Nat :=
  if lo≤h/8 ∧ h/8<hi then some (h-8*lo) else none

theorem segmentProjection_eq (lo hi : Nat) (hits : List Nat) :
    hits.filterMap (segmentProjection lo hi)=
      (restrictHits lo hi hits).map (fun h=>h-8*lo) := by
  induction hits with
  | nil => rfl
  | cons h rest ih =>
    by_cases hh : lo≤h/8 ∧ h/8<hi <;> simp [segmentProjection,restrictHits,hh,ih]

theorem projected_cyclic_exact (pq : Nat) (pc : Fin 8) (base split finish lo hi : Nat)
    (hp : 71≤30*pq+residue pc.val) (hpmax : 30*pq+residue pc.val≤1000004096)
    (hbase : 30*base≤1000000020000000000) (hsplit : 30*split≤1000000020000000000)
    (hlo : 30*lo≤1000000020000000000) (hbs : base≤split) (hsf : split≤finish)
    (hbl : base≤lo) (hlh : lo≤hi) (hhf : hi≤finish) (hside : hi≤split ∨ split≤lo) :
    (cyclicTrace pq pc.val base split finish).filterMap (segmentProjection lo hi)=
      (intervalTrace pq pc.val lo hi).map (fun h=>h-8*lo) := by
  rw [segmentProjection_eq,restrict_cyclic_exact pq pc base split finish lo hi hp hpmax hbase hsplit hlo hbs hsf hbl hlh hhf hside]

theorem projected_scalar_exact (pq : Nat) (pc : Fin 8) (base finish lo hi : Nat)
    (hp : 71≤30*pq+residue pc.val) (hpmax : 30*pq+residue pc.val≤1000004096)
    (hbase : 30*base≤1000000020000000000) (hlo : 30*lo≤1000000020000000000)
    (hbl : base≤lo) (hlh : lo≤hi) (hhf : hi≤finish) :
    (intervalTrace pq pc.val base finish).filterMap (segmentProjection lo hi)=
      (intervalTrace pq pc.val lo hi).map (fun h=>h-8*lo) := by
  rw [segmentProjection_eq,restrict_scalar_exact pq pc base finish lo hi hp hpmax hbase hlo hbl hlh hhf]

theorem completed_stage_projection (programs : List (List Nat)) (ctas : Nat) (actions : List Action)
    (labels : Nat → Nat) (bufCap bump initialCap : Nat) (hb : 1≤bump) (flushes : List FlushAction)
    (hc : 0<ctas)
    (hd : ∀actor,actor<ctas → actor∈(kernelRun programs.length ctas actions
      (freshKernel (fun i=>programs[i]!))).claims.halted)
    (hf : ∀round,round<(actualRounds programs ctas actions labels).length →
      round∈(flushRun flushes ⟨(actualRounds programs ctas actions labels).map (roundBatches bufCap),[]⟩).finished)
    (project : Nat → Option Nat) :
    ((stageOutput programs ctas actions labels bufCap bump initialCap hb flushes).written.filterMap project).Perm
      ((programs.map (fun p=>p.filterMap project)).flatten) := by
  have hp := (completed_stage_conserves programs ctas actions labels bufCap bump initialCap hb flushes hc hd hf).filterMap project
  simpa only [List.filterMap_flatten] using hp

/-- Physical atomic record order is irrelevant to the exact destination bitmap. -/
theorem projected_bitmap_exact (actual expected : List Nat) (hp : actual.Perm expected)
    (mem : Gilbreath.SieveMemory.Memory) (h : Nat) :
    Gilbreath.SieveMemory.readHit (Gilbreath.SieveMemory.writeHits actual mem) h=
      Gilbreath.SieveMemory.readHit (Gilbreath.SieveMemory.writeHits expected mem) h := by
  rw [Gilbreath.SieveMemory.writeHits_order_independent actual expected mem (fun k=>hp.mem_iff)]

def chunkStartSegment (F segment : Nat) : Nat := (segment/F)*F
def chunkFineCount (total F segment : Nat) : Nat := min F (total-chunkStartSegment F segment)

theorem chunk_geometry (total F segment : Nat) (hF : F=64 ∨ F=128) (hi : segment<total) :
    0<chunkFineCount total F segment ∧ chunkFineCount total F segment≤F ∧
    chunkStartSegment F segment≤segment ∧
    segment+1≤chunkStartSegment F segment+chunkFineCount total F segment ∧
    chunkStartSegment F segment+chunkFineCount total F segment≤total := by
  rcases hF with rfl|rfl <;> unfold chunkFineCount chunkStartSegment <;> omega

def physicalStart (cfg : Gilbreath.GpuSieveExecution.Config) (e : PrimeProgram)
    (base F segment : Nat) : Nat :=
  if e.value≤cfg.pmed then base+chunkStartSegment F segment*65536 else base

def physicalFinish (cfg : Gilbreath.GpuSieveExecution.Config) (e : PrimeProgram)
    (base total F segment : Nat) : Nat :=
  if e.value≤cfg.pmed then base+(chunkStartSegment F segment+chunkFineCount total F segment)*65536
  else base+total*65536

def physicalSplit (cfg : Gilbreath.GpuSieveExecution.Config) (e : PrimeProgram)
    (base total F segment ordinal : Nat) : Nat :=
  if e.value≤cfg.pmed then
    base+chunkStartSegment F segment*65536+mediumSplit (chunkFineCount total F segment) (ordinal%256)
  else base+midSplit total F (ordinal%256)

def mediumThreshold (F : Nat) : Nat := if F=64 then 4000000 else 8000000

def hugeThreshold (F : Nat) : Nat := if F=64 then 128000000 else 256000000

def physicalProgram (cfg : Gilbreath.GpuSieveExecution.Config) (e : PrimeProgram)
    (base total F segment ordinal : Nat) : List Nat :=
  if (e.value≤cfg.pmed ∧ e.value≤mediumThreshold F) ∨
      (cfg.pmed<e.value ∧ e.value≤hugeThreshold F) then
    cyclicTrace e.pq e.pc.val (physicalStart cfg e base F segment)
      (physicalSplit cfg e base total F segment ordinal) (physicalFinish cfg e base total F segment)
  else intervalTrace e.pq e.pc.val (physicalStart cfg e base F segment)
    (physicalFinish cfg e base total F segment)

theorem physical_geometry (cfg : Gilbreath.GpuSieveExecution.Config) (e : PrimeProgram)
    (base total F segment ordinal : Nat) (hF : F=64 ∨ F=128) (hi : segment<total) :
    physicalStart cfg e base F segment≤base+segment*65536 ∧
    base+(segment+1)*65536≤physicalFinish cfg e base total F segment ∧
    physicalStart cfg e base F segment≤physicalSplit cfg e base total F segment ordinal ∧
    physicalSplit cfg e base total F segment ordinal≤physicalFinish cfg e base total F segment ∧
    physicalFinish cfg e base total F segment≤base+total*65536 ∧
    (base+(segment+1)*65536≤physicalSplit cfg e base total F segment ordinal ∨
      physicalSplit cfg e base total F segment ordinal≤base+segment*65536) := by
  have hg := chunk_geometry total F segment hF hi
  by_cases hm : e.value≤cfg.pmed
  · simp only [physicalStart,physicalFinish,physicalSplit,hm,ite_true]
    have hs := mediumSplit_bounds (chunkFineCount total F segment) (ordinal%256) hg.1
    have halign : ∃m, chunkStartSegment F segment*65536+
        mediumSplit (chunkFineCount total F segment) (ordinal%256)=m*65536 := by
      unfold mediumSplit
      exact ⟨chunkStartSegment F segment+(if 1<chunkFineCount total F segment then
        ordinal%256%chunkFineCount total F segment else 0),by rw [Nat.add_mul]⟩
    obtain ⟨m,he⟩ := halign
    have hside := source_split_segment_side base segment m
    rw [←he] at hside
    exact ⟨by omega,by omega,by omega,by omega,by omega,by simpa only [Nat.add_assoc] using hside⟩
  · simp only [physicalStart,physicalFinish,physicalSplit,hm,ite_false]
    have hs := midSplit_bounds total F (ordinal%256) hF (by omega)
    have halign : ∃m, midSplit total F (ordinal%256)=m*65536 := by
      unfold midSplit
      dsimp only
      exact ⟨(if 1<(total+F-1)/F then ordinal%256%((total+F-1)/F) else 0)*F,rfl⟩
    obtain ⟨m,he⟩ := halign
    have hside := source_split_segment_side base segment m
    rw [←he] at hside
    exact ⟨by omega,by omega,by omega,by omega,by omega,hside⟩

/-- Full source split/cyclic/scalar adapter. All split and clipping inequalities
are derived from the source formulas, not added to the runtime certificate. -/
theorem physicalProgram_projected_exact (cfg : Gilbreath.GpuSieveExecution.Config) (e : PrimeProgram)
    (base total F segment ordinal : Nat) (hF : F=64 ∨ F=128) (hi : segment<total)
    (hp : 71≤e.value) (hpmax : e.value≤1000004096)
    (hbound : 30*(base+total*65536)≤1000000020000000000) :
    (physicalProgram cfg e base total F segment ordinal).filterMap
        (segmentProjection (base+segment*65536) (base+(segment+1)*65536)) =
      (intervalTrace e.pq e.pc.val (base+segment*65536) (base+(segment+1)*65536)).map
        (fun h=>h-8*(base+segment*65536)) := by
  have hg := physical_geometry cfg e base total F segment ordinal hF hi
  have hloc : base+segment*65536≤base+total*65536 := by omega
  have hlocal := Nat.le_trans (Nat.mul_le_mul_left 30 hloc) hbound
  have hstart := Nat.le_trans (Nat.mul_le_mul_left 30 (Nat.le_trans hg.1 hloc)) hbound
  have hsplit := Nat.le_trans (Nat.mul_le_mul_left 30 (Nat.le_trans hg.2.2.2.1 hg.2.2.2.2.1)) hbound
  have horder : base+segment*65536≤base+(segment+1)*65536 :=
    Nat.add_le_add_left (Nat.mul_le_mul_right 65536 (Nat.le_succ segment)) base
  unfold physicalProgram
  split
  · exact projected_cyclic_exact e.pq e.pc (physicalStart cfg e base F segment)
      (physicalSplit cfg e base total F segment ordinal) (physicalFinish cfg e base total F segment)
      (base+segment*65536) (base+(segment+1)*65536) hp hpmax hstart hsplit hlocal
      hg.2.2.1 hg.2.2.2.1 hg.1 horder hg.2.1 hg.2.2.2.2.2
  · exact projected_scalar_exact e.pq e.pc (physicalStart cfg e base F segment)
      (physicalFinish cfg e base total F segment)
      (base+segment*65536) (base+(segment+1)*65536) hp hpmax hstart hlocal
      hg.1 horder hg.2.1


/-- Executable controls for one physical emitter/buffer stage. Completion is
expressed using CTA return and finished atomic reservations, not buffer equality. -/
structure StageControls where
  ctas : Nat
  actions : List Action
  labels : Nat → Nat
  bufferCap : Nat
  bump : Nat
  initialCap : Nat
  bumpPos : 1≤bump
  flushes : List FlushAction

def StageControls.output (c : StageControls) (programs : List (List Nat)) : Global Nat :=
  stageOutput programs c.ctas c.actions c.labels c.bufferCap c.bump c.initialCap c.bumpPos c.flushes

def StageControls.Completed (c : StageControls) (programs : List (List Nat)) : Prop :=
  0<c.ctas ∧
  (∀actor,actor<c.ctas → actor∈(kernelRun programs.length c.ctas c.actions
    (freshKernel (fun i=>programs[i]!))).claims.halted) ∧
  (∀round,round<(actualRounds programs c.ctas c.actions c.labels).length →
    round∈(flushRun c.flushes ⟨(actualRounds programs c.ctas c.actions c.labels).map
      (roundBatches c.bufferCap),[]⟩).finished)

theorem StageControls.conserves (c : StageControls) (programs : List (List Nat))
    (hc : c.Completed programs) : (c.output programs).written.Perm programs.flatten :=
  completed_stage_conserves programs c.ctas c.actions c.labels c.bufferCap c.bump c.initialCap
    c.bumpPos c.flushes hc.1 hc.2.1 hc.2.2

theorem StageControls.success (c : StageControls) (programs : List (List Nat)) :
    (c.output programs).overflow=false :=
  stageOutput_success programs c.ctas c.actions c.labels c.bufferCap c.bump c.initialCap c.bumpPos c.flushes

/-- Two completed physical stages compose through their concrete transported
records. The intermediate array is the first stage's actual output. -/
theorem completed_two_stage_transport (first second : StageControls)
    (programs : List (List Nat)) (transport : Nat → Option Nat)
    (hfirst : first.Completed programs)
    (hsecond : second.Completed (((first.output programs).written.filterMap transport).map
      (fun x=>[x]))) :
    (second.output (((first.output programs).written.filterMap transport).map (fun x=>[x]))).written.Perm
      (programs.flatten.filterMap transport) := by
  have h1 := (first.conserves programs hfirst).filterMap transport
  have h2 := second.conserves _ hsecond
  have hs : (List.map (fun x=>[x]) ((first.output programs).written.filterMap transport)).flatten=
      (first.output programs).written.filterMap transport := by
    induction (first.output programs).written.filterMap transport with
    | nil => rfl
    | cons a rest ih => simp only [List.map_cons,List.flatten_cons,List.singleton_append,ih]
  rw [hs] at h2
  exact h2.trans h1

/-- The source lane, chunk size, and coarse clipping expressions determine the
projected per-prime queues exactly, including final partial coarse chunks. -/
theorem physicalPrograms_projected_exact (n : Nat) (entries : Fin n → PrimeProgram)
    (cfg : Gilbreath.GpuSieveExecution.Config) (base total F segment : Nat)
    (hF : F=64 ∨ F=128) (hi : segment<total)
    (hp : ∀i,71≤(entries i).value) (hpmax : ∀i,(entries i).value≤1000004096)
    (hbound : 30*(base+total*65536)≤1000000020000000000) :
    (List.ofFn (fun i=>physicalProgram cfg (entries i) base total F segment i.val)).map
      (fun p=>p.filterMap (segmentProjection (base+segment*65536) (base+(segment+1)*65536))) =
    List.ofFn (fun i=>(intervalTrace (entries i).pq (entries i).pc.val
      (base+segment*65536) (base+(segment+1)*65536)).map (fun h=>h-8*(base+segment*65536))) := by
  rw [List.map_ofFn]
  congr 1
  funext i
  exact physicalProgram_projected_exact cfg (entries i) base total F segment i.val hF hi
    (hp i) (hpmax i) hbound


/-- Completed physical emitter output, restricted to one fine segment, has the
exact consecutive wheel-hit multiset of the canonical interval programs. -/
theorem completed_physical_projection (n : Nat) (entries : Fin n → PrimeProgram)
    (cfg : Gilbreath.GpuSieveExecution.Config) (base total F segment : Nat)
    (hF : F=64 ∨ F=128) (hi : segment<total)
    (hp : ∀i,71≤(entries i).value) (hpmax : ∀i,(entries i).value≤1000004096)
    (hbound : 30*(base+total*65536)≤1000000020000000000)
    (controls : StageControls)
    (hc : controls.Completed (List.ofFn (fun i=>physicalProgram cfg (entries i) base total F segment i.val))) :
    ((controls.output (List.ofFn (fun i=>physicalProgram cfg (entries i) base total F segment i.val))).written.filterMap
      (segmentProjection (base+segment*65536) (base+(segment+1)*65536))).Perm
    (List.ofFn (fun i=>(intervalTrace (entries i).pq (entries i).pc.val
      (base+segment*65536) (base+(segment+1)*65536)).map (fun h=>h-8*(base+segment*65536)))).flatten := by
  have he := (controls.conserves _ hc).filterMap
    (segmentProjection (base+segment*65536) (base+(segment+1)*65536))
  rw [List.filterMap_flatten] at he
  rw [physicalPrograms_projected_exact n entries cfg base total F segment hF hi hp hpmax hbound] at he
  exact he


/-- The literal uint4 body enumerates four components for each strided vector;
the scalar tail follows the last complete vector. -/
def fineVectorIndices (count : Nat) : List Nat :=
  ((fixedPrograms 0 (count/4) 256).flatten.flatMap (fun v=>List.range' (4*v) 4)) ++
    List.range' (4*(count/4)) (count%4)

theorem vectorBlocks_exact (n : Nat) :
    ((List.range n).flatMap (fun v=>List.range' (4*v) 4))=List.range (4*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,ih]
    rw [Nat.mul_succ,List.range_add,List.range'_eq_map_range]

theorem fineVectorIndices_exact (count : Nat) :
    (fineVectorIndices count).Perm (List.range count) := by
  have hp := (fixedPrograms_exact 0 (count/4) 256 (by decide)).flatMap_right
    (fun v=>List.range' (4*v) 4)
  simp only [Nat.sub_zero,←List.range_eq_range',vectorBlocks_exact] at hp
  have ha := hp.append_right (List.range' (4*(count/4)) (count%4))
  unfold fineVectorIndices
  have hcount : count=4*(count/4)+count%4 := by omega
  have he : List.range count=List.range (4*(count/4)) ++ List.range' (4*(count/4)) (count%4) := by
    calc List.range count=List.range (4*(count/4)+count%4) := congrArg List.range hcount
         _ = _ := by rw [List.range_add,List.range'_eq_map_range]
  rw [he]
  exact ha


/-- Coarse destination is an address component, rather than bits stored in the
32-bit record. The pair retains precisely those two source quantities. -/
def coarseLocation (F base hit : Nat) : Nat × Nat :=
  let r:=hit/8-base
  (r/(65536*F),recordFor F r (hit%8))

def coarseFineProjection (F segment : Nat) (location : Nat × Nat) : Option Nat :=
  if location.1*F+(location.2 >>> 19)=segment then some (recordHit location.2) else none

/-- Source coarse address plus record's fine_id/in_seg bits is exactly the
absolute-hit segment filter and local-hit translation. -/
theorem coarseFineProjection_exact (F base segment hit : Nat) (hF : F=64 ∨ F=128)
    (hb : base≤hit/8) :
    coarseFineProjection F segment (coarseLocation F base hit)=
      segmentProjection (base+segment*65536) (base+(segment+1)*65536) hit := by
  have hbit : hit%8<8 := Nat.mod_lt _ (by decide)
  unfold coarseFineProjection coarseLocation
  dsimp only
  rw [recordFine_exact F (hit/8-base) (hit%8) hbit,
    record_global_segment F (hit/8-base) hF,recordHit_exact F (hit/8-base) (hit%8) hbit]
  unfold segmentProjection
  have hi : (hit/8-base)/65536=segment ↔
      base+segment*65536≤hit/8 ∧ hit/8<base+(segment+1)*65536 := by omega
  by_cases hs : (hit/8-base)/65536=segment
  · simp only [hs,ite_true,hi.mp hs]
    congr 1
    omega
  · have hn : ¬(base+segment*65536≤hit/8 ∧ hit/8<base+(segment+1)*65536) :=
      fun h=>hs (hi.mpr h)
    simp [hs,hn]


theorem coarseFineProjection_list (F base segment : Nat) (hits : List Nat)
    (hF : F=64 ∨ F=128) (hb : ∀h,h∈hits → base≤h/8) :
    (hits.map (coarseLocation F base)).filterMap (coarseFineProjection F segment)=
      hits.filterMap (segmentProjection (base+segment*65536) (base+(segment+1)*65536)) := by
  induction hits with
  | nil => rfl
  | cons h rest ih =>
    simp only [List.map_cons,List.filterMap_cons]
    rw [coarseFineProjection_exact F base segment h hF (hb h (by simp))]
    rw [ih (fun x hx=>hb x (by simp [hx]))]


def coarseRecordProjection (F base coarse hit : Nat) : Option Nat :=
  let loc:=coarseLocation F base hit
  if loc.1=coarse then some loc.2 else none

def fineRecordProjection (fine record : Nat) : Option Nat :=
  if record >>> 19=fine then some (recordHit record) else none

/-- Literal coarse-buffer selection followed by fine_id selection is the same
single segment restriction; no record can leak into another segment. -/
theorem coarse_then_fine_exact (F base coarse fine hit : Nat)
    (hF : F=64 ∨ F=128) (hf : fine<F) (hb : base≤hit/8) :
    (coarseRecordProjection F base coarse hit).bind (fineRecordProjection fine)=
      segmentProjection (base+(coarse*F+fine)*65536) (base+(coarse*F+fine+1)*65536) hit := by
  rw [←coarseFineProjection_exact F base (coarse*F+fine) hit hF hb]
  unfold coarseRecordProjection coarseLocation fineRecordProjection coarseFineProjection
  dsimp only
  have hbit : hit%8<8 := Nat.mod_lt _ (by decide)
  rw [recordFine_exact F (hit/8-base) (hit%8) hbit]
  have hmod : (hit/8-base)/65536%F<F := Nat.mod_lt _ (by rcases hF with rfl|rfl <;> decide)
  by_cases hc : (hit/8-base)/(65536*F)=coarse
  · simp only [hc,ite_true,Option.bind_some]
    by_cases he : (hit/8-base)/65536%F=fine
    · simp only [recordFine_exact F (hit/8-base) (hit%8) hbit,he,ite_true]
    · have hn : ¬coarse*F+(hit/8-base)/65536%F=coarse*F+fine := by omega
      simp only [recordFine_exact F (hit/8-base) (hit%8) hbit,he,hn,ite_false]
  · simp only [hc,ite_false,Option.bind_none]
    have hn : ¬((hit/8-base)/(65536*F))*F+(hit/8-base)/65536%F=coarse*F+fine := by
      rcases hF with rfl|rfl <;> omega
    simp only [hn,ite_false]

theorem StageControls.projected_conserves (c : StageControls) (programs : List (List Nat))
    (hc : c.Completed programs) (project : Nat → Option Nat) :
    ((c.output programs).written.filterMap project).Perm
      ((programs.map (fun p=>p.filterMap project)).flatten) := by
  have he := (c.conserves programs hc).filterMap project
  simpa only [List.filterMap_flatten] using he


theorem physicalProgram_hit_bounds (cfg : Gilbreath.GpuSieveExecution.Config) (e : PrimeProgram)
    (base total F segment ordinal hit : Nat) (hF : F=64 ∨ F=128) (hi : segment<total)
    (hp : 71≤e.value) (hpmax : e.value≤1000004096)
    (hbound : 30*(base+total*65536)≤1000000020000000000)
    (hh : hit∈physicalProgram cfg e base total F segment ordinal) :
    physicalStart cfg e base F segment≤hit/8 ∧ hit/8<physicalFinish cfg e base total F segment := by
  have hg := physical_geometry cfg e base total F segment ordinal hF hi
  have hlo := Nat.le_trans (Nat.mul_le_mul_left 30 (Nat.le_trans hg.1
    (show base+segment*65536≤base+total*65536 by omega))) hbound
  have hs := Nat.le_trans (Nat.mul_le_mul_left 30 (Nat.le_trans hg.2.2.2.1 hg.2.2.2.2.1)) hbound
  unfold physicalProgram at hh
  split at hh
  · rw [cyclicTrace,List.mem_append] at hh
    rcases hh with hh|hh
    · have he := intervalTrace_hit_bounds e.pq e.pc _ _ hit hp hpmax hs hh
      exact ⟨Nat.le_trans hg.2.2.1 he.1,he.2⟩
    · have he := intervalTrace_hit_bounds e.pq e.pc _ _ hit hp hpmax hlo hh
      exact ⟨he.1,Nat.lt_of_lt_of_le he.2 hg.2.2.2.1⟩
  · exact intervalTrace_hit_bounds e.pq e.pc _ _ hit hp hpmax hlo hh


def sourceCoarseCount (total F : Nat) : Nat := (total+F-1)/F

def mediumChunks (cfg : Gilbreath.GpuSieveExecution.Config) (e : PrimeProgram)
    (base total F ordinal : Nat) : List (List Nat) :=
  (List.range (sourceCoarseCount total F)).map
    (fun cb=>physicalProgram cfg e base total F (cb*F) ordinal)

theorem medium_other_chunk_empty (cfg : Gilbreath.GpuSieveExecution.Config) (e : PrimeProgram)
    (base total F segment ordinal cb : Nat) (hF : F=64 ∨ F=128) (hi : segment<total)
    (hc : cb<sourceCoarseCount total F) (hne : cb≠segment/F) (hm : e.value≤cfg.pmed)
    (hp : 71≤e.value) (hpmax : e.value≤1000004096)
    (hbound : 30*(base+total*65536)≤1000000020000000000) :
    (physicalProgram cfg e base total F (cb*F) ordinal).filterMap
      (segmentProjection (base+segment*65536) (base+(segment+1)*65536))=[] := by
  have hcb : cb*F<total := by
    rcases hF with rfl|rfl <;> unfold sourceCoarseCount at hc <;> omega
  apply List.filterMap_eq_nil_iff.mpr
  intro hit hh
  have he := physicalProgram_hit_bounds cfg e base total F (cb*F) ordinal hit hF hcb hp hpmax hbound hh
  simp only [physicalStart,physicalFinish,hm,ite_true] at he
  have hg : chunkStartSegment F (cb*F)=cb*F := by
    rcases hF with rfl|rfl <;> unfold chunkStartSegment <;> omega
  rw [hg] at he
  have hn := (chunk_geometry total F (cb*F) hF hcb).2.1
  unfold segmentProjection
  have hdis : ¬(base+segment*65536≤hit/8 ∧ hit/8<base+(segment+1)*65536) := by
    rcases hF with rfl|rfl <;> omega
  simp [hdis]

theorem range_select_flatten (n owner : Nat) (xs : List α) (ho : owner<n) :
    ((List.range n).map (fun k=>if k=owner then xs else [])).flatten=xs := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.flatten_append]
    by_cases he : n=owner
    · subst owner
      have hz : ((List.range n).map (fun k=>if k=n then xs else [])).flatten=[] := by
        apply List.flatten_eq_nil_iff.mpr
        intro l hl
        rcases List.mem_map.mp hl with ⟨k,hk,rfl⟩
        simp only [List.mem_range] at hk
        simp [show k≠n by omega]
      simp [hz]
    · have hlt : owner<n := by omega
      rw [ih hlt]
      simp [he]

theorem mediumChunks_projected_exact (cfg : Gilbreath.GpuSieveExecution.Config) (e : PrimeProgram)
    (base total F segment ordinal : Nat) (hF : F=64 ∨ F=128) (hi : segment<total)
    (hm : e.value≤cfg.pmed) (hp : 71≤e.value) (hpmax : e.value≤1000004096)
    (hbound : 30*(base+total*65536)≤1000000020000000000) :
    ((mediumChunks cfg e base total F ordinal).flatten.filterMap
      (segmentProjection (base+segment*65536) (base+(segment+1)*65536)))=
      (intervalTrace e.pq e.pc.val (base+segment*65536) (base+(segment+1)*65536)).map
        (fun h=>h-8*(base+segment*65536)) := by
  rw [List.filterMap_flatten]
  unfold mediumChunks
  rw [List.map_map]
  simp only [Function.comp_def]
  have he : (List.range (sourceCoarseCount total F)).map
      (fun cb=>(physicalProgram cfg e base total F (cb*F) ordinal).filterMap
        (segmentProjection (base+segment*65536) (base+(segment+1)*65536))) =
      (List.range (sourceCoarseCount total F)).map (fun cb=>if cb=segment/F then
        (intervalTrace e.pq e.pc.val (base+segment*65536) (base+(segment+1)*65536)).map
          (fun h=>h-8*(base+segment*65536)) else []) := by
    apply List.map_congr_left
    intro cb hcb
    have hv : cb<sourceCoarseCount total F := List.mem_range.mp hcb
    by_cases hc : cb=segment/F
    · have hg : chunkStartSegment F (cb*F)=chunkStartSegment F segment := by
        rcases hF with rfl|rfl <;> unfold chunkStartSegment <;> omega
      have hpq : physicalProgram cfg e base total F (cb*F) ordinal=
          physicalProgram cfg e base total F segment ordinal := by
        have hs : physicalStart cfg e base F (cb*F)=physicalStart cfg e base F segment := by
          unfold physicalStart; rw [hg]
        have hf : physicalFinish cfg e base total F (cb*F)=physicalFinish cfg e base total F segment := by
          unfold physicalFinish chunkFineCount; rw [hg]
        have hsp : physicalSplit cfg e base total F (cb*F) ordinal=physicalSplit cfg e base total F segment ordinal := by
          unfold physicalSplit chunkFineCount; rw [hg]
        unfold physicalProgram
        rw [hs,hf,hsp]
      rw [hpq,physicalProgram_projected_exact cfg e base total F segment ordinal hF hi hp hpmax hbound]
      simp [hc]
    · simp only [hc,ite_false]
      exact medium_other_chunk_empty cfg e base total F segment ordinal cb hF hi hv hc hm hp hpmax hbound
  rw [he]
  apply range_select_flatten
  rcases hF with rfl|rfl <;> unfold sourceCoarseCount <;> omega


/-- A medium prime has one producer per coarse chunk. Mid/huge primes have
one whole-superinterval producer. These queues are shared by every segment. -/
def wholePrimePrograms (cfg : Gilbreath.GpuSieveExecution.Config) (e : PrimeProgram)
    (base total F ordinal : Nat) : List (List Nat) :=
  if e.value≤cfg.pmed then mediumChunks cfg e base total F ordinal
  else [physicalProgram cfg e base total F 0 ordinal]

/-- Source mid batches number primes relative to p_med_end; medium fixed
assignments number primes relative to p_t1b_end. The input inventory begins at
p_t1b_end, so the medium-prefix length is subtracted only for mid/huge. -/
def sourceMidBegin (n : Nat) (entries : Fin n → PrimeProgram)
    (cfg : Gilbreath.GpuSieveExecution.Config) : Nat :=
  ((List.ofFn entries).takeWhile (fun e=>decide (e.value≤cfg.pmed))).length

def sourceOrdinal (n : Nat) (entries : Fin n → PrimeProgram)
    (cfg : Gilbreath.GpuSieveExecution.Config) (i : Fin n) : Nat :=
  if (entries i).value≤cfg.pmed then i.val else i.val-sourceMidBegin n entries cfg

def wholePrograms (n : Nat) (entries : Fin n → PrimeProgram)
    (cfg : Gilbreath.GpuSieveExecution.Config) (base total F : Nat) : List (List Nat) :=
  (List.ofFn (fun i=>wholePrimePrograms cfg (entries i) base total F (sourceOrdinal n entries cfg i))).flatten

theorem wholePrimePrograms_projected_exact (cfg : Gilbreath.GpuSieveExecution.Config) (e : PrimeProgram)
    (base total F segment ordinal : Nat) (hF : F=64 ∨ F=128) (hi : segment<total)
    (hp : 71≤e.value) (hpmax : e.value≤1000004096)
    (hbound : 30*(base+total*65536)≤1000000020000000000) :
    (wholePrimePrograms cfg e base total F ordinal).flatten.filterMap
      (segmentProjection (base+segment*65536) (base+(segment+1)*65536))=
    (intervalTrace e.pq e.pc.val (base+segment*65536) (base+(segment+1)*65536)).map
      (fun h=>h-8*(base+segment*65536)) := by
  unfold wholePrimePrograms
  by_cases hm : e.value≤cfg.pmed
  · simp only [hm,ite_true]
    exact mediumChunks_projected_exact cfg e base total F segment ordinal hF hi hm hp hpmax hbound
  · simp only [hm,ite_false,List.flatten_singleton]
    have he : physicalProgram cfg e base total F 0 ordinal=
        physicalProgram cfg e base total F segment ordinal := by
      simp only [physicalProgram,physicalStart,physicalFinish,physicalSplit,hm,ite_false]
    rw [he]
    exact physicalProgram_projected_exact cfg e base total F segment ordinal hF hi hp hpmax hbound

theorem wholePrograms_projected_exact (n : Nat) (entries : Fin n → PrimeProgram)
    (cfg : Gilbreath.GpuSieveExecution.Config) (base total F segment : Nat)
    (hF : F=64 ∨ F=128) (hi : segment<total)
    (hp : ∀i,71≤(entries i).value) (hpmax : ∀i,(entries i).value≤1000004096)
    (hbound : 30*(base+total*65536)≤1000000020000000000) :
    (wholePrograms n entries cfg base total F).flatten.filterMap
      (segmentProjection (base+segment*65536) (base+(segment+1)*65536))=
    (List.ofFn (fun i=>(intervalTrace (entries i).pq (entries i).pc.val
      (base+segment*65536) (base+(segment+1)*65536)).map
        (fun h=>h-8*(base+segment*65536)))).flatten := by
  unfold wholePrograms
  rw [List.flatten_flatten,List.filterMap_flatten,List.map_map,List.map_ofFn]
  congr 1
  congr 1
  funext i
  exact wholePrimePrograms_projected_exact cfg (entries i) base total F segment (sourceOrdinal n entries cfg i) hF hi
    (hp i) (hpmax i) hbound


/-- Fixed producers (medium, huge, fine readers) have no dynamic claim counter.
Their executed indexed-pop choices retain the source wheel/read cursor; labels
identify each independent CTA/bucket round. -/
structure FixedBufferControls where
  choices : List Nat
  labels : Nat → Nat
  bufferCap : Nat
  bump : Nat
  initialCap : Nat
  bumpPos : 1≤bump
  flushes : List FlushAction

def FixedBufferControls.events (c : FixedBufferControls) (programs : List (List Nat)) : List Nat :=
  (emitRun c.choices programs).2

def FixedBufferControls.rounds (c : FixedBufferControls) (programs : List (List Nat)) : List (List Nat) :=
  groupedRounds c.labels (c.events programs)

def FixedBufferControls.reservations (c : FixedBufferControls) (programs : List (List Nat)) : List (List Nat) :=
  reservationEvents c.bufferCap (c.rounds programs) c.flushes

def FixedBufferControls.output (c : FixedBufferControls) (programs : List (List Nat)) : Global Nat :=
  reserveBatches (retryCapacity (c.reservations programs).flatten.length c.bump c.initialCap c.bumpPos)
    (c.reservations programs) ⟨0,[],false⟩

def FixedBufferControls.Completed (c : FixedBufferControls) (programs : List (List Nat)) : Prop :=
  (emitRun c.choices programs).1.all List.isEmpty=true ∧
  (∀round,round<(c.rounds programs).length →
    round∈(flushRun c.flushes ⟨(c.rounds programs).map (roundBatches c.bufferCap),[]⟩).finished)

theorem FixedBufferControls.success (c : FixedBufferControls) (programs : List (List Nat)) :
    (c.output programs).overflow=false := by
  apply reserveBatches_safe
  · rfl
  · simpa only [Nat.zero_add] using retryCapacity_sufficient _ _ _ c.bumpPos

theorem FixedBufferControls.conserves (c : FixedBufferControls) (programs : List (List Nat))
    (hc : c.Completed programs) : (c.output programs).written.Perm programs.flatten := by
  have he := emitRun_complete c.choices programs hc.1
  have hg := groupedRounds_conserves c.labels (c.events programs)
  have hf := completed_flush_interleaving c.flushes ((c.rounds programs).map (roundBatches c.bufferCap))
    (by simpa only [List.length_map] using hc.2)
  have hb := buffer_pipeline_exact c.bufferCap
    (retryCapacity (c.reservations programs).flatten.length c.bump c.initialCap c.bumpPos)
    (c.rounds programs) (c.reservations programs) hf (c.success programs)
  exact (hb.trans hg).trans he.conserves

/-- One completed shared whole-supersegment event stream refines all fine
segments simultaneously. Medium queues are indexed by both prime and chunk. -/
theorem completed_whole_projection (n : Nat) (entries : Fin n → PrimeProgram)
    (cfg : Gilbreath.GpuSieveExecution.Config) (base total F segment : Nat)
    (hF : F=64 ∨ F=128) (hi : segment<total)
    (hp : ∀i,71≤(entries i).value) (hpmax : ∀i,(entries i).value≤1000004096)
    (hbound : 30*(base+total*65536)≤1000000020000000000)
    (controls : FixedBufferControls) (hc : controls.Completed (wholePrograms n entries cfg base total F)) :
    ((controls.output (wholePrograms n entries cfg base total F)).written.filterMap
      (segmentProjection (base+segment*65536) (base+(segment+1)*65536))).Perm
    (List.ofFn (fun i=>(intervalTrace (entries i).pq (entries i).pc.val
      (base+segment*65536) (base+(segment+1)*65536)).map
        (fun h=>h-8*(base+segment*65536)))).flatten := by
  have he := (controls.conserves _ hc).filterMap
    (segmentProjection (base+segment*65536) (base+(segment+1)*65536))
  rw [wholePrograms_projected_exact n entries cfg base total F segment hF hi hp hpmax hbound] at he
  exact he


theorem FixedBufferControls.transported (c : FixedBufferControls) (programs : List (List Nat))
    (project : Nat → Option Nat)
    (hc : c.Completed (programs.map (fun p=>p.filterMap project))) :
    (c.output (programs.map (fun p=>p.filterMap project))).written.Perm
      (programs.flatten.filterMap project) := by
  have he := c.conserves _ hc
  simpa only [List.filterMap_flatten] using he

theorem coarse_then_fine_list (F base coarse fine : Nat) (hits : List Nat)
    (hF : F=64 ∨ F=128) (hf : fine<F) (hb : ∀h,h∈hits → base≤h/8) :
    (hits.filterMap (coarseRecordProjection F base coarse)).filterMap (fineRecordProjection fine)=
    hits.filterMap (segmentProjection (base+(coarse*F+fine)*65536)
      (base+(coarse*F+fine+1)*65536)) := by
  rw [List.filterMap_filterMap]
  induction hits with
  | nil => rfl
  | cons h rest ih =>
    simp only [List.filterMap_cons]
    rw [coarse_then_fine_exact F base coarse fine h hF hf (hb h (by simp))]
    rw [ih (fun x hx=>hb x (by simp [hx]))]

/-- The coarse array is the concrete output of the completed coarse emitter.
The final argument is supplied by the literal completed FineScatterExecution
read/flush theorem, and concerns that actual array, never a desired hit list. -/
theorem completed_coarse_fine_transport (coarseControl : FixedBufferControls)
    (programs : List (List Nat)) (F base coarse fine : Nat)
    (hF : F=64 ∨ F=128) (hf : fine<F) (hb : ∀h,h∈programs.flatten → base≤h/8)
    (hc : coarseControl.Completed (programs.map (fun p=>p.filterMap (coarseRecordProjection F base coarse))))
    (fineOutput : List Nat)
    (hFine : fineOutput.Perm
      ((coarseControl.output (programs.map (fun p=>p.filterMap
        (coarseRecordProjection F base coarse)))).written.filterMap (fineRecordProjection fine))) :
    fineOutput.Perm (programs.flatten.filterMap (segmentProjection
      (base+(coarse*F+fine)*65536) (base+(coarse*F+fine+1)*65536))) := by
  have he := (coarseControl.transported programs (coarseRecordProjection F base coarse) hc).filterMap
    (fineRecordProjection fine)
  rw [coarse_then_fine_list F base coarse fine programs.flatten hF hf hb] at he
  exact hFine.trans he


/-- Partition of the shared producer inventory into direct-medium queues and
coarse-mid/huge queues. A tag selects the actual destination stage, not hits. -/
def taggedWholePrograms (n : Nat) (entries : Fin n → PrimeProgram)
    (cfg : Gilbreath.GpuSieveExecution.Config) (base total F : Nat) : List (Bool × List Nat) :=
  (List.ofFn (fun i=>
    if (entries i).value≤cfg.pmed then
      (mediumChunks cfg (entries i) base total F (sourceOrdinal n entries cfg i)).map (fun p=>(true,p))
    else [(false,physicalProgram cfg (entries i) base total F 0 (sourceOrdinal n entries cfg i))])).flatten

def directPrograms (tagged : List (Bool × List Nat)) : List (List Nat) :=
  (tagged.filter Prod.fst).map Prod.snd

def coarsePrograms (tagged : List (Bool × List Nat)) : List (List Nat) :=
  (tagged.filter (fun x=>!x.1)).map Prod.snd

theorem taggedWholePrograms_values (n : Nat) (entries : Fin n → PrimeProgram)
    (cfg : Gilbreath.GpuSieveExecution.Config) (base total F : Nat) :
    (taggedWholePrograms n entries cfg base total F).map Prod.snd=
      wholePrograms n entries cfg base total F := by
  unfold taggedWholePrograms wholePrograms
  rw [List.map_flatten,List.map_ofFn]
  congr 1
  congr 1
  funext i
  unfold wholePrimePrograms
  split <;> rename_i h <;> simp [h,Function.comp_def]

theorem source_stages_partition (n : Nat) (entries : Fin n → PrimeProgram)
    (cfg : Gilbreath.GpuSieveExecution.Config) (base total F : Nat) :
    (directPrograms (taggedWholePrograms n entries cfg base total F) ++
      coarsePrograms (taggedWholePrograms n entries cfg base total F)).Perm
        (wholePrograms n entries cfg base total F) := by
  have he := (List.filter_append_perm Prod.fst (taggedWholePrograms n entries cfg base total F)).map Prod.snd
  simp only [List.map_append] at he
  rw [taggedWholePrograms_values] at he
  exact he


theorem wholePrimePrograms_hit_base (cfg : Gilbreath.GpuSieveExecution.Config) (e : PrimeProgram)
    (base total F ordinal hit : Nat) (hF : F=64 ∨ F=128) (ht : 0<total)
    (hp : 71≤e.value) (hpmax : e.value≤1000004096)
    (hbound : 30*(base+total*65536)≤1000000020000000000)
    (hh : hit∈(wholePrimePrograms cfg e base total F ordinal).flatten) : base≤hit/8 := by
  have get (segment : Nat) (hi : segment<total)
      (hh : hit∈physicalProgram cfg e base total F segment ordinal) : base≤hit/8 := by
    have he := (physicalProgram_hit_bounds cfg e base total F segment ordinal hit hF hi hp hpmax hbound hh).1
    have hb : base≤physicalStart cfg e base F segment := by
      unfold physicalStart
      split <;> omega
    exact Nat.le_trans hb he
  unfold wholePrimePrograms at hh
  split at hh
  · rcases List.mem_flatten.mp hh with ⟨program,hpgr,hh⟩
    rcases List.mem_map.mp hpgr with ⟨cb,hcb,rfl⟩
    have hc : cb<sourceCoarseCount total F := List.mem_range.mp hcb
    apply get (cb*F) _ hh
    rcases hF with rfl|rfl <;> unfold sourceCoarseCount at hc <;> omega
  · simp only [List.flatten_singleton] at hh
    exact get 0 ht hh

theorem wholePrograms_hit_base (n : Nat) (entries : Fin n → PrimeProgram)
    (cfg : Gilbreath.GpuSieveExecution.Config) (base total F hit : Nat)
    (hF : F=64 ∨ F=128) (ht : 0<total)
    (hp : ∀i,71≤(entries i).value) (hpmax : ∀i,(entries i).value≤1000004096)
    (hbound : 30*(base+total*65536)≤1000000020000000000)
    (hh : hit∈(wholePrograms n entries cfg base total F).flatten) : base≤hit/8 := by
  unfold wholePrograms at hh
  rw [List.flatten_flatten] at hh
  rcases List.mem_flatten.mp hh with ⟨hits,hhits,hh⟩
  rcases List.mem_map.mp hhits with ⟨program,hprogram,rfl⟩
  rcases List.mem_ofFn.mp hprogram with ⟨i,rfl⟩
  exact wholePrimePrograms_hit_base cfg (entries i) base total F (sourceOrdinal n entries cfg i) hit hF ht (hp i) (hpmax i) hbound hh

theorem wholePrimePrograms_hit_bounds (cfg : Gilbreath.GpuSieveExecution.Config) (e : PrimeProgram)
    (base total F ordinal hit : Nat) (hF : F=64 ∨ F=128) (ht : 0<total)
    (hp : 71≤e.value) (hpmax : e.value≤1000004096)
    (hbound : 30*(base+total*65536)≤1000000020000000000)
    (hh : hit∈(wholePrimePrograms cfg e base total F ordinal).flatten) :
    base≤hit/8 ∧ hit/8<base+total*65536 := by
  refine ⟨wholePrimePrograms_hit_base cfg e base total F ordinal hit hF ht hp hpmax hbound hh,?_⟩
  have get (segment : Nat) (hi : segment<total)
      (hh : hit∈physicalProgram cfg e base total F segment ordinal) : hit/8<base+total*65536 := by
    have he := (physicalProgram_hit_bounds cfg e base total F segment ordinal hit hF hi hp hpmax hbound hh).2
    exact Nat.lt_of_lt_of_le he (physical_geometry cfg e base total F segment ordinal hF hi).2.2.2.2.1
  unfold wholePrimePrograms at hh
  split at hh
  · rcases List.mem_flatten.mp hh with ⟨program,hpgr,hh⟩
    rcases List.mem_map.mp hpgr with ⟨cb,hcb,rfl⟩
    have hc : cb<sourceCoarseCount total F := List.mem_range.mp hcb
    apply get (cb*F) _ hh
    rcases hF with rfl|rfl <;> unfold sourceCoarseCount at hc <;> omega
  · simp only [List.flatten_singleton] at hh
    exact get 0 ht hh

theorem wholePrograms_hit_bounds (n : Nat) (entries : Fin n → PrimeProgram)
    (cfg : Gilbreath.GpuSieveExecution.Config) (base total F hit : Nat)
    (hF : F=64 ∨ F=128) (ht : 0<total)
    (hp : ∀i,71≤(entries i).value) (hpmax : ∀i,(entries i).value≤1000004096)
    (hbound : 30*(base+total*65536)≤1000000020000000000)
    (hh : hit∈(wholePrograms n entries cfg base total F).flatten) :
    base≤hit/8 ∧ hit/8<base+total*65536 := by
  unfold wholePrograms at hh
  rw [List.flatten_flatten] at hh
  rcases List.mem_flatten.mp hh with ⟨hits,hhits,hh⟩
  rcases List.mem_map.mp hhits with ⟨program,hprogram,rfl⟩
  rcases List.mem_ofFn.mp hprogram with ⟨i,rfl⟩
  exact wholePrimePrograms_hit_bounds cfg (entries i) base total F (sourceOrdinal n entries cfg i) hit hF ht (hp i) (hpmax i) hbound hh

theorem completed_whole_hit_bounds (n : Nat) (entries : Fin n → PrimeProgram)
    (cfg : Gilbreath.GpuSieveExecution.Config) (base total F hit : Nat)
    (hF : F=64 ∨ F=128) (ht : 0<total)
    (hp : ∀i,71≤(entries i).value) (hpmax : ∀i,(entries i).value≤1000004096)
    (hbound : 30*(base+total*65536)≤1000000020000000000)
    (controls : FixedBufferControls) (hc : controls.Completed (wholePrograms n entries cfg base total F))
    (hh : hit∈(controls.output (wholePrograms n entries cfg base total F)).written) :
    base≤hit/8 ∧ hit/8<base+total*65536 :=
  wholePrograms_hit_bounds n entries cfg base total F hit hF ht hp hpmax hbound
    ((controls.conserves _ hc).mem_iff.mp hh)

/-- Final adapter uses one shared direct-medium execution and one shared
coarse-mid/huge execution. Only their concrete returned arrays are projected
per segment; neither source producer program is rerun for each segment. -/
theorem completed_source_pipeline (n : Nat) (entries : Fin n → PrimeProgram)
    (cfg : Gilbreath.GpuSieveExecution.Config) (base total F coarse fine : Nat)
    (hF : F=64 ∨ F=128) (hf : fine<F) (hi : coarse*F+fine<total)
    (hp : ∀i,71≤(entries i).value) (hpmax : ∀i,(entries i).value≤1000004096)
    (hbound : 30*(base+total*65536)≤1000000020000000000)
    (directControl coarseControl : FixedBufferControls)
    (hd : directControl.Completed (directPrograms (taggedWholePrograms n entries cfg base total F)))
    (hc : coarseControl.Completed (coarsePrograms (taggedWholePrograms n entries cfg base total F)))
    (fineOutput : List Nat)
    (hFine : fineOutput.Perm
      (((coarseControl.output (coarsePrograms (taggedWholePrograms n entries cfg base total F))).written.filterMap
        (coarseRecordProjection F base coarse)).filterMap (fineRecordProjection fine))) :
    (((directControl.output (directPrograms (taggedWholePrograms n entries cfg base total F))).written.filterMap
      (segmentProjection (base+(coarse*F+fine)*65536) (base+(coarse*F+fine+1)*65536))) ++ fineOutput).Perm
    (List.ofFn (fun i=>(intervalTrace (entries i).pq (entries i).pc.val
      (base+(coarse*F+fine)*65536) (base+(coarse*F+fine+1)*65536)).map
        (fun h=>h-8*(base+(coarse*F+fine)*65536)))).flatten := by
  let tagged:=taggedWholePrograms n entries cfg base total F
  let project:=segmentProjection (base+(coarse*F+fine)*65536) (base+(coarse*F+fine+1)*65536)
  have hb : ∀h,h∈(coarsePrograms tagged).flatten → base≤h/8 := by
    intro h hh
    have hpart := (source_stages_partition n entries cfg base total F).flatten
    have hm : h∈(directPrograms tagged++coarsePrograms tagged).flatten := by
      rw [List.flatten_append]
      exact List.mem_append.mpr (Or.inr hh)
    exact wholePrograms_hit_base n entries cfg base total F h hF (by omega) hp hpmax hbound
      (hpart.mem_iff.mp hm)
  have hm := (directControl.conserves _ hd).filterMap project
  have hcf := ((coarseControl.conserves _ hc).filterMap (coarseRecordProjection F base coarse)).filterMap
    (fineRecordProjection fine)
  rw [coarse_then_fine_list F base coarse fine (coarsePrograms tagged).flatten hF hf hb] at hcf
  have he := hm.append (hFine.trans hcf)
  have partition := (source_stages_partition n entries cfg base total F).flatten.filterMap project
  simp only [List.flatten_append,List.filterMap_append] at partition
  have result := he.trans partition
  rw [wholePrograms_projected_exact n entries cfg base total F (coarse*F+fine) hF hi hp hpmax hbound] at result
  exact result

end Gilbreath.ScatterProjection
