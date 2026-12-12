import Gilbreath.ModeledProgram

set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000

namespace Gilbreath.RuntimeCounters
open Gilbreath Gilbreath.Problem Gilbreath.Wheel Gilbreath.Phase1 Gilbreath.Phase1.Buckets
open Gilbreath.ModeledProgram Gilbreath.Phase1Host Gilbreath.GpuSieveExecution Gilbreath.ScatterProjection

/-- Reservations are observed at their actual destination, never as a fictitious
single uint32 counter shared by all coarse/segment buckets. -/
def projectBatches (project : Nat → Option Nat) (batches : List (List Nat)) : List (List Nat) :=
  batches.map (fun batch=>batch.filterMap project)

theorem projectBatches_flatten (project : Nat → Option Nat) (batches : List (List Nat)) :
    (projectBatches project batches).flatten=batches.flatten.filterMap project := by
  exact (List.filterMap_flatten).symm

theorem fixed_written (controls : FixedBufferControls) (programs : List (List Nat)) :
    (controls.output programs).written=(controls.reservations programs).flatten := by
  have hh := reserveBatches_exact _ _ _ (controls.success programs)
  simpa only [FixedBufferControls.output,List.nil_append] using hh

def coarseBatches (X : Nat) (c : Trace.Config) (t : HostCoverage.Task) (ev : PhysicalEvents X)
    (cb : Nat) : List (List Nat) :=
  projectBatches (coarseRecordProjection (sourceFineCount c) (t.coreL/30) cb)
    (ev.coarse.reservations (coarsePrograms (sourceTagged X c t ev.model)))

def segmentBatches (X : Nat) (c : Trace.Config) (t : HostCoverage.Task) (ev : PhysicalEvents X)
    (i : Nat) : List (List Nat) :=
  projectBatches (segmentProjection (segmentByte (t.coreL/30) i) (segmentByte (t.coreL/30) i+65536))
    (ev.direct.reservations (directPrograms (sourceTagged X c t ev.model))) ++
  projectBatches (fineRecordProjection (i%sourceFineCount c))
    ((ev.fine (i/sourceFineCount c)).reservations (Gilbreath.FineScatterExecution.programs
      (encodedCoarse X c t ev (i/sourceFineCount c)) (sourceReadCtas c t)))

theorem coarseBatches_records (X : Nat) (c : Trace.Config) (t : HostCoverage.Task) (ev : PhysicalEvents X)
    (cb : Nat) : (coarseBatches X c t ev cb).flatten=encodedCoarse X c t ev cb := by
  unfold coarseBatches encodedCoarse coarseSource
  rw [projectBatches_flatten,fixed_written]

theorem segmentBatches_records (X : Nat) (c : Trace.Config) (t : HostCoverage.Task) (ev : PhysicalEvents X)
    (i : Nat) : (segmentBatches X c t ev i).flatten=transportedBuckets X c t ev i := by
  unfold segmentBatches transportedBuckets directSource fineSource
  rw [List.flatten_append,projectBatches_flatten,projectBatches_flatten,fixed_written,fixed_written]

theorem segment_records_bound (X : Nat) (c : Trace.Config) (t : HostCoverage.Task) (ev : PhysicalEvents X)
    (hc : Trace.ConfigValid c) (hX : X≤10^18) (ht : t∈HostCoverage.tasks X c.nseg 0 HostCoverage.S)
    (hd : PhysicalCompleted X c t ev) (i : Nat) (hi : i<t.coreSegs+t.haloSegs) :
    (transportedBuckets X c t ev i).length≤2133342080 := by
  have hin := derived_inputs X c t ev.model hc hX ht
  let H:=windowH (t.coreL/30) (t.coreSegs+t.haloSegs) X
  have ha := activeBase_exact _ _ _ hin.baseExact hin.rootCovered
  have hH : H≤1000000020000000000 := Nat.le_trans (Nat.min_le_right _ _) hin.geometry.endBound
  have hm := activeRoot_max H hH
  have hgeom := segment_geometry _ _ _ i hin.geometry hi
  have hbound := source_bucket_count (configs X c t ev.model i) (activePrimes X t ev.model)
    (activeRoot H+1) (segmentByte (t.coreL/30) i) ha hm hc.2.2.2.2.2.2.1
    (by omega) (by
      intro e he
      have hs := hin.split i hi e he
      refine ⟨hs.1,hs.2,?_⟩
      exact Nat.le_trans (Nat.mul_le_mul_left 30 hs.2) hgeom.2.2)
    (hin.schedule i hi)
  have hp := (transportedBuckets_canonical X c t ev hin hd.1 i hi).trans
    (production_bucketLocal X c t ev.model hin i hi).symm
  rw [hp.length_eq]
  have hw : (bucketResult (preparedConfig (configs X c t ev.model i))).written=
      (configs X c t ev.model i).reservationOrder.flatten := by
    have hh := reserveBatches_exact _ _ _ (preparedConfig_success (configs X c t ev.model i))
    simpa only [List.nil_append,bucketResult,preparedConfig] using hh
  rw [List.length_map,hw]
  exact hbound


theorem segment_destination_bound (X : Nat) (c : Trace.Config) (t : HostCoverage.Task) (ev : PhysicalEvents X)
    (hc : Trace.ConfigValid c) (hX : X≤10^18) (ht : t∈HostCoverage.tasks X c.nseg 0 HostCoverage.S)
    (hd : PhysicalCompleted X c t ev) (i : Nat) (hi : i<t.coreSegs+t.haloSegs) :
    (segmentBatches X c t ev i).flatten.length≤2133342080 := by
  rw [segmentBatches_records]
  exact segment_records_bound X c t ev hc hX ht hd i hi

/-- Every attempted source reservation advances exactly, including attempts
which set the capacity flag. Counter wrap cannot erase that flag. -/
theorem destination_counter_prefix (batches : List (List Nat)) (n : Nat)
    (hb : batches.flatten.length≤2468886648) :
    (counter32 (batches.take n) 0).toNat=(batches.take n).flatten.length ∧
    (batches.take n).flatten.length<2^32 := by
  have hp : (batches.take n).flatten.length≤batches.flatten.length := by
    have hh := congrArg (fun xs : List (List Nat)=>xs.flatten.length) (List.take_append_drop n batches)
    rw [List.flatten_append,List.length_append] at hh
    omega
  have hn : (batches.take n).flatten.length≤2468886648 := Nat.le_trans hp hb
  exact ⟨production_counter32_exact _ hn,by omega⟩

theorem segment_destination_u32 (X : Nat) (c : Trace.Config) (t : HostCoverage.Task) (ev : PhysicalEvents X)
    (hc : Trace.ConfigValid c) (hX : X≤10^18) (ht : t∈HostCoverage.tasks X c.nseg 0 HostCoverage.S)
    (hd : PhysicalCompleted X c t ev) (i n : Nat) (hi : i<t.coreSegs+t.haloSegs) :
    (counter32 ((segmentBatches X c t ev i).take n) 0).toNat=
      ((segmentBatches X c t ev i).take n).flatten.length ∧
    ((segmentBatches X c t ev i).take n).flatten.length<2^32 :=
  destination_counter_prefix _ n (by have hh:=segment_destination_bound X c t ev hc hX ht hd i hi;omega)

/-- The source retry starts each attempt from counter0, empty storage and a
clear flag; no failed attempt's prefix can contaminate the successful replay. -/
def attempt (cap : Nat) (batches : List (List Nat)) : Global Nat :=
  reserveBatches cap batches ⟨0,[],false⟩

theorem attempt_flag (cap : Nat) (batches : List (List Nat)) :
    (attempt cap batches).overflow=false ↔ batches.flatten.length≤cap := by
  simpa only [attempt,Nat.zero_add] using
    (reserveBatches_overflow_iff cap batches ⟨0,[],false⟩ (by change 0≤cap;omega) rfl)

theorem attempt_counter (cap : Nat) (batches : List (List Nat)) :
    (attempt cap batches).counter=batches.flatten.length := by
  simpa only [attempt,Nat.zero_add] using reserveBatches_counter cap batches ⟨0,[],false⟩

theorem successful_attempt (cap : Nat) (batches : List (List Nat))
    (h : batches.flatten.length≤cap) :
    (attempt cap batches).overflow=false ∧ (attempt cap batches).counter=batches.flatten.length ∧
    (attempt cap batches).written=batches.flatten := by
  have hf := (attempt_flag cap batches).mpr h
  refine ⟨hf,attempt_counter _ _,?_⟩
  simpa only [attempt,List.nil_append] using reserveBatches_exact cap batches ⟨0,[],false⟩ hf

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

theorem segment_retry_reset_conservation (X : Nat) (c : Trace.Config) (t : HostCoverage.Task)
    (ev : PhysicalEvents X) (hc : Trace.ConfigValid c) (hX : X≤10^18)
    (ht : t∈HostCoverage.tasks X c.nseg 0 HostCoverage.S) (hd : PhysicalCompleted X c t ev)
    (i : Nat) (hi : i<t.coreSegs+t.haloSegs) (initial : BitVec 32) :
    let batches:=segmentBatches X c t ev i
    let cap:=retryCapacity batches.flatten.length 32768 initial.toNat (by decide)
    cap<2^32 ∧ (attempt cap batches).overflow=false ∧
      (attempt cap batches).counter=batches.flatten.length ∧
      (attempt cap batches).written=transportedBuckets X c t ev i := by
  dsimp only
  have hb := segment_destination_bound X c t ev hc hX ht hd i hi
  have hu := bucket_retry_u32 _ initial.toNat hb initial.isLt
  have hs := successful_attempt (retryCapacity _ 32768 initial.toNat (by decide)) (segmentBatches X c t ev i)
    (retryCapacity_sufficient _ 32768 initial.toNat (by decide))
  exact ⟨hu,hs.1,hs.2.1,hs.2.2.trans (segmentBatches_records X c t ev i)⟩

theorem restrict_interval_perm (pq : Nat) (pc : Fin 8) (base finish lo hi : Nat)
    (hp : 71≤30*pq+residue pc.val) (hpmax : 30*pq+residue pc.val≤1000004096)
    (hbase : 30*base≤1000000020000000000) (hlo : 30*lo≤1000000020000000000)
    (hbl : base≤lo) (hhf : hi≤finish) :
    (restrictHits lo hi (intervalTrace pq pc.val base finish)).Perm (intervalTrace pq pc.val lo hi) := by
  have hn : (restrictHits lo hi (intervalTrace pq pc.val base finish)).Nodup :=
    List.Pairwise.filter _ (intervalTrace_nodup pq pc base finish hp hpmax hbase)
  apply (List.perm_ext_iff_of_nodup hn (intervalTrace_nodup pq pc lo hi hp hpmax hlo)).mpr
  intro h
  have hg := intervalTrace_complete pq pc base finish (decodeHit h) hp hpmax hbase
  have hl := intervalTrace_complete pq pc lo hi (decodeHit h) hp hpmax hlo
  rw [mem_map_decode_self] at hg hl
  simp only [restrictHits,List.mem_filter,decide_eq_true_eq,hg,restrict_decoded_bounds,hl]
  constructor
  · rintro ⟨⟨q,hq,hx,hB,hp2,hF⟩,hL,hH⟩
    exact ⟨q,hq,hx,hL,hp2,hH⟩
  · rintro ⟨q,hq,hx,hL,hp2,hH⟩
    exact ⟨⟨q,hq,hx,by omega,hp2,by omega⟩,hL,hH⟩

theorem coarse_projection_length (F base finish cb : Nat) (hits : List Nat)
    (hF : F=64 ∨ F=128) (hb : ∀h∈hits,base≤h/8 ∧ h/8<finish) :
    (hits.filterMap (coarseRecordProjection F base cb)).length=
      (restrictHits (base+cb*(65536*F)) (min finish (base+(cb+1)*(65536*F))) hits).length := by
  induction hits with
  | nil => rfl
  | cons h hits ih =>
    have hh := hb h (by simp)
    have he : (h/8-base)/(65536*F)=cb ↔
        base+cb*(65536*F)≤h/8 ∧ h/8<min finish (base+(cb+1)*(65536*F)) := by
      rcases hF with rfl|rfl <;> omega
    have hi := ih (fun k hk=>hb k (by simp [hk]))
    rw [List.filterMap_cons]
    unfold restrictHits
    rw [List.filter_cons]
    by_cases hc : (h/8-base)/(65536*F)=cb
    · have hpj : coarseRecordProjection F base cb h=some (recordFor F (h/8-base) (h%8)) := by
        simp [coarseRecordProjection,coarseLocation,hc]
      rw [hpj]
      simp only [he.mp hc,List.length_cons]
      exact congrArg Nat.succ hi
    · have hpj : coarseRecordProjection F base cb h=none := by
        simp [coarseRecordProjection,coarseLocation,hc]
      have hn := mt he.mpr hc
      rw [hpj]
      simp only [hn,decide_false]
      exact hi

theorem physical_coarse_period_bound (cfg : GpuSieveExecution.Config) (e : PrimeProgram)
    (base total F ordinal cb : Nat) (hF : F=64 ∨ F=128) (ht : 0<total)
    (hcb : cb*F<total) (hmed : cfg.pmed<e.value) (hp : 71≤e.value) (hpmax : e.value≤1000004096)
    (hbound : 30*(base+total*65536)≤1000000020000000000) :
    ((physicalProgram cfg e base total F 0 ordinal).filterMap (coarseRecordProjection F base cb)).length≤
      8*(8388608/e.value+1) := by
  let lo:=base+cb*(65536*F)
  let hi:=min (base+total*65536) (base+(cb+1)*(65536*F))
  have hm : ¬e.value≤cfg.pmed := by omega
  have hb : base≤lo ∧ lo≤hi ∧ hi≤base+total*65536 ∧ hi-lo≤8388608 := by
    rcases hF with rfl|rfl <;> unfold lo hi <;> omega
  have hg := physical_geometry cfg e base total F 0 ordinal hF ht
  simp only [physicalStart,physicalFinish,hm,ite_false] at hg
  have hlo : 30*lo≤1000000020000000000 :=
    Nat.le_trans (Nat.mul_le_mul_left 30 (Nat.le_trans hb.2.1 hb.2.2.1)) hbound
  have hbase : 30*base≤1000000020000000000 := by omega
  have hs : 30*physicalSplit cfg e base total F 0 ordinal≤1000000020000000000 :=
    Nat.le_trans (Nat.mul_le_mul_left 30 hg.2.2.2.1) hbound
  have hr : ∀h∈physicalProgram cfg e base total F 0 ordinal,base≤h/8 ∧ h/8<base+total*65536 := by
    intro h hh
    have he := physicalProgram_hit_bounds cfg e base total F 0 ordinal h hF ht hp hpmax hbound hh
    simpa only [physicalStart,physicalFinish,hm,ite_false] using he
  rw [coarse_projection_length F base (base+total*65536) cb _ hF hr]
  change (restrictHits lo hi (physicalProgram cfg e base total F 0 ordinal)).length≤_
  have he : (restrictHits lo hi (physicalProgram cfg e base total F 0 ordinal)).Perm
      (intervalTrace e.pq e.pc.val lo hi) := by
    unfold physicalProgram
    split
    · simp only [physicalStart,physicalFinish,hm,ite_false]
      exact restrict_cyclic_perm e.pq e.pc base _ _ lo hi hp hpmax hbase hs hlo hg.2.2.1 hg.2.2.2.1
        hb.1 hb.2.1 hb.2.2.1
    · simp only [physicalStart,physicalFinish,hm,ite_false]
      exact restrict_interval_perm e.pq e.pc base _ lo hi hp hpmax hbase hlo hb.1 hb.2.2.1
  rw [he.length_eq]
  have hl := intervalTrace_length e.pq e.pc lo hi hp hpmax hlo hb.2.1
  have hd : (hi-lo)/e.value≤8388608/e.value := Nat.div_le_div_right hb.2.2.2
  exact Nat.le_trans hl (by change 8*((hi-lo)/e.value+1)≤_;omega)

theorem coarsePrograms_flatten (n : Nat) (entries : Fin n → PrimeProgram)
    (cfg : GpuSieveExecution.Config) (base total F : Nat) :
    (coarsePrograms (taggedWholePrograms n entries cfg base total F)).flatten=
    (List.ofFn (fun i=>if (entries i).value≤cfg.pmed then [] else
      physicalProgram cfg (entries i) base total F 0 (sourceOrdinal n entries cfg i))).flatten := by
  unfold coarsePrograms taggedWholePrograms
  rw [List.filter_flatten,List.map_flatten,List.flatten_flatten]
  simp only [List.map_ofFn]
  congr 2
  funext i
  by_cases hm : (entries i).value≤cfg.pmed
  · simp [hm,List.filter_map]
  · simp [hm]

theorem sum_ite_filter (xs : List α) (p : α → Bool) (w : α → Nat) :
    (xs.map (fun x=>if p x then 0 else w x)).sum=((xs.filter (fun x=>!p x)).map w).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hx : p x <;> simp [hx,ih]

theorem coarsePrograms_period_bound (n : Nat) (entries : Fin n → PrimeProgram)
    (cfg : GpuSieveExecution.Config) (base total F cb : Nat) (hF : F=64 ∨ F=128) (ht : 0<total)
    (hcb : cb*F<total) (hp : ∀i,71≤(entries i).value ∧ (entries i).value≤1000004096)
    (hbound : 30*(base+total*65536)≤1000000020000000000) :
    (((coarsePrograms (taggedWholePrograms n entries cfg base total F)).flatten).filterMap
      (coarseRecordProjection F base cb)).length≤
    ((((List.ofFn entries).filter (fun e=>cfg.pmed<e.value)).map PrimeProgram.value).map
      (fun p=>8*(8388608/p+1))).sum := by
  rw [coarsePrograms_flatten,List.filterMap_flatten,List.length_flatten]
  simp only [List.map_map,List.map_ofFn,Function.comp_def]
  have hsum : (List.ofFn (fun i=>
      ((if (entries i).value≤cfg.pmed then [] else
        physicalProgram cfg (entries i) base total F 0 (sourceOrdinal n entries cfg i)).filterMap
          (coarseRecordProjection F base cb)).length)).sum≤
      (List.ofFn (fun i=>if (entries i).value≤cfg.pmed then 0 else 8*(8388608/(entries i).value+1))).sum := by
    have hh := sum_map_le (List.finRange n)
      (fun i=>((if (entries i).value≤cfg.pmed then [] else
        physicalProgram cfg (entries i) base total F 0 (sourceOrdinal n entries cfg i)).filterMap
          (coarseRecordProjection F base cb)).length)
      (fun i=>if (entries i).value≤cfg.pmed then 0 else 8*(8388608/(entries i).value+1)) (by
        intro i _
        by_cases hm : (entries i).value≤cfg.pmed
        · simp [hm]
        · simp only [hm,ite_false]
          exact physical_coarse_period_bound cfg (entries i) base total F _ cb hF ht hcb
            (by omega) (hp i).1 (hp i).2 hbound)
    simpa only [List.finRange,List.map_ofFn,Function.comp_def] using hh
  apply Nat.le_trans hsum
  have he := sum_ite_filter (List.ofFn entries) (fun e=>decide (e.value≤cfg.pmed))
    (fun e=>8*(8388608/e.value+1))
  simp only [List.map_ofFn,Function.comp_def,decide_eq_true_eq] at he
  rw [he]
  have hf : ((List.ofFn entries).filter (fun x=>!decide (x.value≤cfg.pmed)))=
      (List.ofFn entries).filter (fun e=>cfg.pmed<e.value) := by
    apply List.filter_congr
    intro e _
    by_cases hm : e.value≤cfg.pmed
    · have hn : ¬cfg.pmed<e.value := by omega
      simp [hm,hn]
    · have hn : cfg.pmed<e.value := by omega
      simp [hm,hn]
  rw [hf]
  exact Nat.le_refl _

theorem largeEntries_values (ps : List Nat) (hp : ∀p∈ps,Prime p) :
    (largeEntries ps).map PrimeProgram.value=ps.filter (fun p=>67<p) := by
  unfold largeEntries
  rw [List.map_map]
  have he : (ps.filter (fun p=>67<p)).map (fun p=>(entry p).value)=
      (ps.filter (fun p=>67<p)).map id := by
    apply List.map_congr_left
    intro p hm
    have hh:=List.mem_filter.mp hm
    exact entry_value p (Gilbreath.WheelPrimality.prime_eligible p (hp p hh.1) (by
      have ht : 67<p := of_decide_eq_true hh.2
      omega))
  simpa only [Function.comp_def,List.map_id] using he

theorem sourceEntries_values_nodup (X : Nat) (c : Trace.Config) (t : HostCoverage.Task) (ev : Events X)
    (hin : Inputs (generatedBase X ev) (BaseInitialization.baseLimit X ev.outer+1) (t.coreL/30)
      t.coreSegs t.haloSegs X (configs X c t ev)) :
    ((sourceEntries X c t ev).map PrimeProgram.value).Nodup := by
  have he := activeBase_exact _ _ _ hin.baseExact hin.rootCovered
  have hn : (activePrimes X t ev).Nodup := by
    change (activeBase _ _).Nodup
    rw [he]
    exact (primesBelow_ordered _).imp (by intro a b hab;omega)
  have hp := activePrimes_valid X c t ev hin
  have hl : ((largeEntries (activePrimes X t ev)).map PrimeProgram.value).Nodup := by
    rw [largeEntries_values _ (fun p hm=>(hp p hm).1)]
    exact hn.filter _
  unfold sourceEntries bucketEntries
  have hf := List.filter_map (f:=PrimeProgram.value) (p:=fun p=>decide ((seedConfig c (t.coreL/30)).pcut<p))
    (l:=largeEntries (activePrimes X t ev))
  simp only [Function.comp_def] at hf
  rw [←hf]
  exact hl.filter _

theorem coarse_records_bound (X : Nat) (c : Trace.Config) (t : HostCoverage.Task) (ev : PhysicalEvents X)
    (hc : Trace.ConfigValid c) (hX : X≤10^18) (ht : t∈HostCoverage.tasks X c.nseg 0 HostCoverage.S)
    (hd : PhysicalCompleted X c t ev) (cb : Nat)
    (hcb : cb<sourceCoarseCount (t.coreSegs+t.haloSegs) (sourceFineCount c)) :
    (encodedCoarse X c t ev cb).length≤2468886648 := by
  have hin := derived_inputs X c t ev.model hc hX ht
  let es:=sourceEntries X c t ev.model
  let F:=sourceFineCount c
  have hF : F=64 ∨ F=128 := by unfold F sourceFineCount;split <;> simp
  have hcb' : cb*F<t.coreSegs+t.haloSegs := by
    change cb<sourceCoarseCount (t.coreSegs+t.haloSegs) F at hcb
    rcases hF with h|h <;> unfold sourceCoarseCount at hcb <;> simp only [h] at hcb ⊢ <;> omega
  have hv : ∀i : Fin es.length,71≤es[i.val].value ∧ es[i.val].value≤1000004096 := by
    intro i
    exact productionEntries_valid X c t ev.model hin _ (List.getElem_mem i.isLt)
  have hp := coarsePrograms_period_bound es.length (fun i=>es[i.val]) (seedConfig c (t.coreL/30))
    (t.coreL/30) (t.coreSegs+t.haloSegs) F cb hF hin.geometry.positive hcb' hv
    (by simpa only [segmentByte,Nat.mul_comm] using hin.geometry.endBound)
  have hperm := (ev.coarse.conserves _ hd.1.2.1).filterMap (coarseRecordProjection F (t.coreL/30) cb)
  change (encodedCoarse X c t ev cb).Perm
    (((coarsePrograms (sourceTagged X c t ev.model)).flatten).filterMap
      (coarseRecordProjection F (t.coreL/30) cb)) at hperm
  rw [hperm.length_eq]
  apply Nat.le_trans hp
  rw [List.ofFn_getElem]
  apply coarse_counter_bound _ 8388608 _ _ (by omega)
  · have hf := List.filter_map (f:=PrimeProgram.value) (p:=fun p=>decide ((seedConfig c (t.coreL/30)).pmed<p))
      (l:=es)
    simp only [Function.comp_def] at hf
    rw [←hf]
    exact (sourceEntries_values_nodup X c t ev.model hin).filter _
  · intro p hm
    rcases List.mem_map.mp hm with ⟨e,he,rfl⟩
    have hes := List.mem_filter.mp he
    have hv := productionEntries_valid X c t ev.model hin e hes.1
    have hmed : c.pmed<e.value := of_decide_eq_true hes.2
    have h500 := hc.2.2.2.2.2.2.2.1
    exact ⟨by omega,hv.2,e.eligible⟩

/-- Source shared counters/buffers are local to a destination. Projection
therefore precedes bufferedRound, instead of buffering all destinations together. -/
def localAtomicQueues (controls : FixedBufferControls) (programs : List (List Nat))
    (project : Nat → Option Nat) : List (List (List Nat)) :=
  (controls.rounds programs).map (fun round=>roundBatches controls.bufferCap (round.filterMap project))

theorem localAtomicQueues_records (controls : FixedBufferControls) (programs : List (List Nat))
    (project : Nat → Option Nat) (hd : controls.Completed programs) :
    (localAtomicQueues controls programs project).flatten.flatten.Perm
      ((controls.output programs).written.filterMap project) := by
  have he := Gilbreath.WorkDistribution.emitRun_complete controls.choices programs hd.1
  have hr := groupedRounds_conserves controls.labels (controls.events programs)
  have hp : (controls.rounds programs).flatten.Perm (controls.output programs).written :=
    (hr.trans he.conserves).trans (controls.conserves programs hd).symm
  have hb := mapped_rounds_conserve controls.bufferCap
    ((controls.rounds programs).map (fun round=>round.filterMap project))
  have hc := hp.filterMap project
  rw [List.filterMap_flatten] at hc
  simpa only [localAtomicQueues,List.map_map,Function.comp_def] using hb.trans hc

def coarseAtomicQueues (X : Nat) (c : Trace.Config) (t : HostCoverage.Task) (ev : PhysicalEvents X)
    (cb : Nat) : List (List (List Nat)) :=
  localAtomicQueues ev.coarse (coarsePrograms (sourceTagged X c t ev.model))
    (coarseRecordProjection (sourceFineCount c) (t.coreL/30) cb)

def segmentAtomicQueues (X : Nat) (c : Trace.Config) (t : HostCoverage.Task) (ev : PhysicalEvents X)
    (i : Nat) : List (List (List Nat)) :=
  localAtomicQueues ev.direct (directPrograms (sourceTagged X c t ev.model))
    (segmentProjection (segmentByte (t.coreL/30) i) (segmentByte (t.coreL/30) i+65536)) ++
  localAtomicQueues (ev.fine (i/sourceFineCount c))
    (Gilbreath.FineScatterExecution.programs (encodedCoarse X c t ev (i/sourceFineCount c)) (sourceReadCtas c t))
    (fineRecordProjection (i%sourceFineCount c))

theorem coarseAtomicQueues_records (X : Nat) (c : Trace.Config) (t : HostCoverage.Task)
    (ev : PhysicalEvents X) (hd : PhysicalCompleted X c t ev) (cb : Nat) :
    (coarseAtomicQueues X c t ev cb).flatten.flatten.Perm (encodedCoarse X c t ev cb) :=
  localAtomicQueues_records _ _ _ hd.1.2.1

theorem segmentAtomicQueues_records (X : Nat) (c : Trace.Config) (t : HostCoverage.Task)
    (ev : PhysicalEvents X) (hd : PhysicalCompleted X c t ev) (i : Nat) (hi : i<t.coreSegs+t.haloSegs) :
    (segmentAtomicQueues X c t ev i).flatten.flatten.Perm (transportedBuckets X c t ev i) := by
  have hF : sourceFineCount c=64 ∨ sourceFineCount c=128 := by unfold sourceFineCount;split <;> simp
  have hcb : i/sourceFineCount c<sourceCoarseCount (t.coreSegs+t.haloSegs) (sourceFineCount c) := by
    rcases hF with h|h <;> simp only [h,sourceCoarseCount] <;> omega
  have ha := localAtomicQueues_records ev.direct (directPrograms (sourceTagged X c t ev.model))
    (segmentProjection (segmentByte (t.coreL/30) i) (segmentByte (t.coreL/30) i+65536)) hd.1.1
  have hb := localAtomicQueues_records (ev.fine (i/sourceFineCount c))
    (Gilbreath.FineScatterExecution.programs (encodedCoarse X c t ev (i/sourceFineCount c)) (sourceReadCtas c t))
    (fineRecordProjection (i%sourceFineCount c)) (hd.1.2.2 _ hcb)
  simpa only [segmentAtomicQueues,List.flatten_append,transportedBuckets,directSource,fineSource] using ha.append hb

structure DestinationSafe (queues : List (List (List Nat))) (records : List Nat) (bound : Nat) : Prop where
  conservation : queues.flatten.flatten.Perm records
  countBound : records.length≤bound
  atomicWords : ∀events,Interleaves queues events → ∀n,
    (counter32 (events.take n) 0).toNat=(events.take n).flatten.length ∧
      (events.take n).flatten.length<2^32
  sharedWords : ∀round∈queues,round.flatten.length<2^32

theorem member_length_le_flatten (xs : List (List α)) (x : List α) (hx : x∈xs) :
    x.length≤xs.flatten.length := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with he|he
    · subst x
      simp only [List.flatten_cons,List.length_append]
      omega
    · have hh:=ih he
      simp only [List.flatten_cons,List.length_append]
      omega

theorem destination_safe (queues : List (List (List Nat))) (records : List Nat) (bound : Nat)
    (hp : queues.flatten.flatten.Perm records) (hb : records.length≤bound) (hbound : bound≤2468886648) :
    DestinationSafe queues records bound := by
  refine ⟨hp,hb,?_,?_⟩
  · intro events hs n
    have he := hs.conserves.flatten
    apply destination_counter_prefix
    rw [he.length_eq,hp.length_eq]
    omega
  · intro round hr
    have hm := member_length_le_flatten (queues.map List.flatten) round.flatten (List.mem_map.mpr ⟨round,hr,rfl⟩)
    rw [←List.flatten_flatten] at hm
    have he := hp.length_eq
    omega

theorem maximumCount_le (records : List (List Nat)) (bound : Nat)
    (h : ∀xs∈records,xs.length≤bound) : maximumCount records≤bound := by
  induction records with
  | nil => simp [maximumCount]
  | cons xs rest ih =>
    have hx := h xs (by simp)
    have hr := ih (by intro ys hy;exact h ys (by simp [hy]))
    simp only [maximumCount]
    exact Nat.max_le.mpr ⟨hx,hr⟩

theorem maximumCount_le_iff (records : List (List Nat)) (cap : Nat) :
    maximumCount records≤cap ↔ ∀xs∈records,xs.length≤cap :=
  ⟨fun h xs hx=>Nat.le_trans (maximumCount_member records xs hx) h,maximumCount_le records cap⟩

/-- A common reset/replay uses ONE cap for every destination. Host success is
exactly max(count[d])<=cap, not independent per-destination retry capacities. -/
theorem common_attempt_flags (batches : List (List (List Nat))) (cap : Nat) :
    (∀bs∈batches,(attempt cap bs).overflow=false) ↔
      maximumCount (batches.map List.flatten)≤cap := by
  rw [maximumCount_le_iff]
  constructor
  · intro h xs hx
    rcases List.mem_map.mp hx with ⟨bs,hbs,rfl⟩
    exact (attempt_flag cap bs).mp (h bs hbs)
  · intro h bs hbs
    exact (attempt_flag cap bs).mpr (h bs.flatten (List.mem_map.mpr ⟨bs,hbs,rfl⟩))

def commonCapacity (destinations : List (List Nat)) (bump : Nat) (hb : 1≤bump) (initial : BitVec 32) : Nat :=
  retryCapacity (maximumCount destinations) bump initial.toNat hb

def CommonSafe (destinations : List (List Nat)) (bump : Nat) (hb : 1≤bump) : Prop :=
  ∀initial : BitVec 32,let cap:=commonCapacity destinations bump hb initial
    cap<2^32 ∧ ∀records∈destinations,∀batches : List (List Nat),batches.flatten.Perm records →
      (attempt cap batches).overflow=false ∧ (attempt cap batches).counter=records.length ∧
        (attempt cap batches).written.Perm records

theorem common_safe (destinations : List (List Nat)) (bump bound : Nat) (hb : 1≤bump)
    (hcount : ∀records∈destinations,records.length≤bound)
    (hgrowth : ∀required cap,required≤bound → cap<2^32 → retryCapacity required bump cap hb<2^32) :
    CommonSafe destinations bump hb := by
  intro initial
  have hmax := maximumCount_le destinations bound hcount
  refine ⟨hgrowth _ _ hmax initial.isLt,?_⟩
  intro records hr batches hp
  have hfit : batches.flatten.length≤commonCapacity destinations bump hb initial := by
    rw [hp.length_eq]
    exact Nat.le_trans (maximumCount_member destinations records hr)
      (retryCapacity_sufficient _ bump initial.toNat hb)
  have hs := successful_attempt _ batches hfit
  exact ⟨hs.1,hs.2.1.trans hp.length_eq,hs.2.2 ▸ hp⟩

def destinationList (count : Nat) (records : Nat → List Nat) : List (List Nat) :=
  (List.range count).map records

def CommonExecutionSafe (count : Nat) (records : Nat → List Nat)
    (queues : Nat → List (List (List Nat))) (bump : Nat) (hb : 1≤bump) : Prop :=
  (∀cap,∀events : Nat → List (List Nat),(∀d,d<count → Interleaves (queues d) (events d)) →
    ((∀d,d<count → (attempt cap (events d)).overflow=false) ↔
      maximumCount (destinationList count records)≤cap)) ∧
  ∀initial : BitVec 32,let cap:=commonCapacity (destinationList count records) bump hb initial
    cap<2^32 ∧ ∀d,d<count → ∀events,Interleaves (queues d) events →
      (attempt cap events).overflow=false ∧ (attempt cap events).counter=(records d).length ∧
        (attempt cap events).written.Perm (records d)

theorem common_execution_safe (count : Nat) (records : Nat → List Nat)
    (queues : Nat → List (List (List Nat))) (bump bound : Nat) (hb : 1≤bump)
    (hsafe : ∀d,d<count → DestinationSafe (queues d) (records d) bound)
    (hgrowth : ∀required cap,required≤bound → cap<2^32 → retryCapacity required bump cap hb<2^32) :
    CommonExecutionSafe count records queues bump hb := by
  have hconserve (d : Nat) (hd : d<count) (events : List (List Nat))
      (he : Interleaves (queues d) events) : events.flatten.Perm (records d) :=
    (he.conserves.flatten).trans (hsafe d hd).conservation
  constructor
  · intro cap events he
    rw [maximumCount_le_iff]
    constructor
    · intro hall xs hx
      rcases List.mem_map.mp hx with ⟨d,hd,rfl⟩
      have hp := hconserve d (List.mem_range.mp hd) (events d) (he d (List.mem_range.mp hd))
      rw [←hp.length_eq]
      exact (attempt_flag cap _).mp (hall d (List.mem_range.mp hd))
    · intro hall d hd
      apply (attempt_flag cap _).mpr
      have hp := hconserve d hd (events d) (he d hd)
      rw [hp.length_eq]
      exact hall (records d) (List.mem_map.mpr ⟨d,List.mem_range.mpr hd,rfl⟩)
  · intro initial
    have hs := common_safe (destinationList count records) bump bound hb (by
      intro xs hx
      rcases List.mem_map.mp hx with ⟨d,hd,rfl⟩
      exact (hsafe d (List.mem_range.mp hd)).countBound) hgrowth initial
    refine ⟨hs.1,?_⟩
    intro d hd events he
    exact hs.2 (records d) (List.mem_map.mpr ⟨d,List.mem_range.mpr hd,rfl⟩) events (hconserve d hd events he)

structure OperationalSafe (X : Nat) (c : Trace.Config) (t : HostCoverage.Task) (ev : PhysicalEvents X) : Prop where
  coarse : ∀cb,cb<sourceCoarseCount (t.coreSegs+t.haloSegs) (sourceFineCount c) →
    DestinationSafe (coarseAtomicQueues X c t ev cb) (encodedCoarse X c t ev cb) 2468886648
  segment : ∀i,i<t.coreSegs+t.haloSegs →
    DestinationSafe (segmentAtomicQueues X c t ev i) (transportedBuckets X c t ev i) 2133342080
  commonCoarse : CommonExecutionSafe (sourceCoarseCount (t.coreSegs+t.haloSegs) (sourceFineCount c))
    (encodedCoarse X c t ev) (coarseAtomicQueues X c t ev) 131072 (by decide)
  commonSegment : CommonExecutionSafe (t.coreSegs+t.haloSegs)
    (transportedBuckets X c t ev) (segmentAtomicQueues X c t ev) 32768 (by decide)

theorem physical_completed_safe (X : Nat) (c : Trace.Config) (t : HostCoverage.Task) (ev : PhysicalEvents X)
    (hc : Trace.ConfigValid c) (hX : X≤10^18) (ht : t∈HostCoverage.tasks X c.nseg 0 HostCoverage.S)
    (hd : PhysicalCompleted X c t ev) : OperationalSafe X c t ev := by
  have hcoarse : ∀cb,cb<sourceCoarseCount (t.coreSegs+t.haloSegs) (sourceFineCount c) →
      DestinationSafe (coarseAtomicQueues X c t ev cb) (encodedCoarse X c t ev cb) 2468886648 := by
    intro cb hcb
    exact destination_safe _ _ _ (coarseAtomicQueues_records X c t ev hd cb)
      (coarse_records_bound X c t ev hc hX ht hd cb hcb) (Nat.le_refl _)
  have hsegment : ∀i,i<t.coreSegs+t.haloSegs →
      DestinationSafe (segmentAtomicQueues X c t ev i) (transportedBuckets X c t ev i) 2133342080 := by
    intro i hi
    exact destination_safe _ _ _ (segmentAtomicQueues_records X c t ev hd i hi)
      (segment_records_bound X c t ev hc hX ht hd i hi) (by omega)
  exact ⟨hcoarse,hsegment,
    common_execution_safe _ _ _ 131072 2468886648 (by decide) hcoarse coarse_retry_u32,
    common_execution_safe _ _ _ 32768 2133342080 (by decide) hsegment bucket_retry_u32⟩

theorem emit_operational_safe (X : Nat) (c : Trace.Config) (t : HostCoverage.Task) (r : Trace.Record)
    (he : ModeledProgram.Emit X c t r) :
    ∃ev : PhysicalEvents X,PhysicalCompleted X c t ev ∧ OperationalSafe X c t ev ∧
      r=project X t (physicalSuper X c t ev) (physicalCoreG X c t ev) := by
  rcases he with ⟨hc,hX,ht,ev,hd,hr⟩
  exact ⟨ev,hd,physical_completed_safe X c t ev hc hX ht hd,hr⟩

theorem destination_atomic_add (queues : List (List (List Nat))) (records : List Nat) (bound : Nat)
    (h : DestinationSafe queues records bound) (events : List (List Nat))
    (he : Interleaves queues events) (i : Nat) (hi : i<events.length) :
    let old:=counter32 (events.take i) 0
    let size:=(events[i]).length
    (old+BitVec.ofNat 32 size).toNat=old.toNat+size ∧ old.toNat+size<2^32 := by
  dsimp only
  have hp := h.atomicWords events he i
  have hn := h.atomicWords events he (i+1)
  rw [List.take_succ_eq_append_getElem hi,List.flatten_append,List.length_append] at hn
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at hn
  have hb : (counter32 (events.take i) 0).toNat+(events[i]).length<2^32 := by omega
  refine ⟨?_,hb⟩
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

/-- Literal low-bit capacity alignment, with no arithmetic remainder gloss. -/
theorem align4_word (x : BitVec 32) :
    (x &&& (~~~(3#32))).toNat=(x.toNat/4)*4 := by
  have hn := x.isLt
  have hd := Nat.and_div_two_pow (a:=x.toNat) (b:=4294967292) (n:=2)
  have hm := Nat.and_mod_two_pow (a:=x.toNat) (b:=4294967292) (n:=2)
  have hq : x.toNat/4<2^30 := by omega
  have ha : (x.toNat/4)&&&1073741823=x.toNat/4 :=
    Nat.and_two_pow_sub_one_of_lt_two_pow hq
  simp only [show 2^2=4 by decide,show 4294967292/4=1073741823 by decide,ha] at hd
  simp only [show 2^2=4 by decide,show 4294967292%4=0 by decide,Nat.and_zero] at hm
  change x.toNat &&& 4294967292= _
  omega

/-- Source uint64 multiply/divide/add, cast to uint32, then +3 and &~3. -/
def sourceGrow (bump : Nat) (cap : BitVec 32) : BitVec 32 :=
  let wide:=(BitVec.ofNat 64 cap.toNat*3#64)/2#64+BitVec.ofNat 64 bump
  (BitVec.ofNat 32 wide.toNat+3#32) &&& (~~~(3#32))

theorem sourceGrow_exact (bump : Nat) (cap : BitVec 32)
    (hb : bump<2^32)
    (hsmall : cap.toNat*3/2+bump+3<2^32) :
    (sourceGrow bump cap).toNat=growCap bump cap.toNat := by
  have hcap := cap.isLt
  have hmul : cap.toNat*3<2^64 := by omega
  have hadd : cap.toNat*3/2+bump<2^64 := by omega
  have hw : ((BitVec.ofNat 64 cap.toNat*3#64)/2#64+BitVec.ofNat 64 bump).toNat=
      cap.toNat*3/2+bump := by
    have hc64 : cap.toNat<2^64 := by omega
    have hb64 : bump<2^64 := by omega
    simp only [BitVec.toNat_add,BitVec.toNat_udiv,BitVec.toNat_mul,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hc64,Nat.mod_eq_of_lt hb64,
      show (3:Nat)%2^64=3 by decide,show (2:Nat)%2^64=2 by decide,
      Nat.mod_eq_of_lt hmul,Nat.mod_eq_of_lt hadd]
  unfold sourceGrow
  rw [align4_word]
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat,hw]
  unfold growCap
  congr 2
  omega

theorem coarse_growth_word (required : Nat) (cap : BitVec 32)
    (hr : required≤2468886648) (hc : cap.toNat<required) :
    (sourceGrow 131072 cap).toNat=growCap 131072 cap.toNat ∧
      cap.toNat<(sourceGrow 131072 cap).toNat ∧ (sourceGrow 131072 cap).toNat<2^32 := by
  have he := sourceGrow_exact 131072 cap (by decide)
    (coarse_capacity_growth_nonwrap cap.toNat (by omega))
  exact ⟨he,he ▸ growCap_progress 131072 cap.toNat (by decide),
    he ▸ coarse_retry_step_nonwrap required cap.toNat hr hc⟩

theorem segment_growth_word (required : Nat) (cap : BitVec 32)
    (hr : required≤2133342080) (hc : cap.toNat<required) :
    (sourceGrow 32768 cap).toNat=growCap 32768 cap.toNat ∧
      cap.toNat<(sourceGrow 32768 cap).toNat ∧ (sourceGrow 32768 cap).toNat<2^32 := by
  have he := sourceGrow_exact 32768 cap (by decide)
    (segment_capacity_growth_nonwrap cap.toNat (by omega))
  exact ⟨he,he ▸ growCap_progress 32768 cap.toNat (by decide),
    he ▸ segment_retry_step_nonwrap required cap.toNat hr hc⟩

end Gilbreath.RuntimeCounters
