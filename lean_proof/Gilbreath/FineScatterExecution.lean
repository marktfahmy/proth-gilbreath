import Gilbreath.ScatterProjection

namespace Gilbreath.FineScatterExecution
open Gilbreath.ScatterProjection
open Gilbreath.Phase1.Buckets

/-- Consecutive clipped blocks, including empty blocks beyond the endpoint. -/
def blocks (count width owners : Nat) : List (List Nat) :=
  (List.range owners).map (fun b => List.range' (b*width) (min width (count-b*width)))

theorem blocks_flatten (count width owners : Nat) :
    (blocks count width owners).flatten = List.range (min count (owners*width)) := by
  induction owners with
  | zero => simp [blocks]
  | succ n ih =>
    unfold blocks at *
    rw [List.range_succ,List.map_append,List.flatten_append]
    simp only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil]
    rw [ih]
    by_cases h : count ≤ n*width
    · have hz : count-n*width=0 := by omega
      have hm : min count (n*width)=count := Nat.min_eq_left h
      have hm' : min count ((n+1)*width)=count := Nat.min_eq_left (by
        rw [Nat.add_mul]; omega)
      simp [hz,hm,hm']
    · have hm : min count (n*width)=n*width := Nat.min_eq_right (by omega)
      have he : min count ((n+1)*width)=n*width+min width (count-n*width) := by
        rw [Nat.add_mul]; omega
      rw [hm,he,List.range_add,List.range'_eq_map_range]

/-- Source subCTA ranges: start=sub*align4(ceil(count/ctas)). -/
def chunkIndices (count ctas : Nat) : List (List Nat) := blocks count (fineChunk count ctas) ctas

theorem flatMap_append_perm {α β : Type} (xs : List α) (f g : α → List β) :
    (xs.flatMap (fun x=>f x++g x)).Perm (xs.flatMap f++xs.flatMap g) := by
  induction xs with
  | nil => exact .refl _
  | cons a xs ih =>
    simp only [List.flatMap_cons]
    have h := List.Perm.append_left (f a++g a) ih
    have he : (f a++g a)++(xs.flatMap f++xs.flatMap g)=
        f a++(g a++xs.flatMap f)++xs.flatMap g := by simp [List.append_assoc]
    rw [he] at h
    exact h.trans (by
      have hh := (List.perm_append_comm (l₁:=g a) (l₂:=xs.flatMap f)).append_right (xs.flatMap g)
      simpa only [List.append_assoc] using hh.append_left (f a))

theorem tail_indices (n m base : Nat) :
    ((List.range n).flatMap (fun t=>if t<m then [base+t] else []))=
      List.range' base (min n m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,ih]
    by_cases h : n<m
    · have h₁ : min n m=n := Nat.min_eq_left (by omega)
      have h₂ : min (n+1) m=n+1 := Nat.min_eq_left (by omega)
      rw [ite_eq_left h,h₁,h₂]
      have hh := List.range'_append_1 (s:=base) (m:=n) (n:=1)
      simpa using hh
    · have h₁ : min n m=m := Nat.min_eq_right (by omega)
      have h₂ : min (n+1) m=m := Nat.min_eq_right (by omega)
      simp [h,h₁,h₂]

/-- Literal per-thread vector loop followed by that thread's scalar tail. -/
def threadIndices (count tid : Nat) : List Nat :=
  ((Gilbreath.WorkDistribution.strideLoop (count/4) 256 (count/4) tid).flatMap
    (fun v=>List.range' (4*v) 4)) ++
  (if tid<count%4 then [4*(count/4)+tid] else [])

def threadPrograms (count : Nat) : List (List Nat) :=
  (List.range 256).map (threadIndices count)

theorem threadPrograms_exact (count : Nat) :
    (threadPrograms count).flatten.Perm (List.range count) := by
  have h := flatMap_append_perm (List.range 256)
    (fun tid=>(Gilbreath.WorkDistribution.strideLoop (count/4) 256 (count/4) tid).flatMap
      (fun v=>List.range' (4*v) 4))
    (fun tid=>if tid<count%4 then [4*(count/4)+tid] else [])
  rw [tail_indices] at h
  have hm : min 256 (count%4)=count%4 := Nat.min_eq_right (by omega)
  rw [hm] at h
  have he : (threadPrograms count).flatten=
      (List.range 256).flatMap (fun tid=>
        (Gilbreath.WorkDistribution.strideLoop (count/4) 256 (count/4) tid).flatMap
          (fun v=>List.range' (4*v) 4) ++
          if tid<count%4 then [4*(count/4)+tid] else []) := rfl
  rw [he]
  apply h.trans
  have hv : ((List.range 256).flatMap (fun tid=>
      (Gilbreath.WorkDistribution.strideLoop (count/4) 256 (count/4) tid).flatMap
        (fun v=>List.range' (4*v) 4))) ++ List.range' (4*(count/4)) (count%4)=
      fineVectorIndices count := by
    unfold fineVectorIndices Gilbreath.WorkDistribution.fixedPrograms
    simp only [Nat.zero_add,List.flatMap_def,List.map_flatten,List.map_map]
    rw [List.flatten_flatten]
    simp only [List.map_map,Function.comp_def]
  rw [hv]
  exact fineVectorIndices_exact count

/-- Source round rbase+=9216; each uint4 read has four ordered components. -/
def roundIndices (start count : Nat) : List (List Nat) :=
  (List.range ((count+9215)/9216)).map (fun r =>
    (fineVectorIndices (min 9216 (count-r*9216))).map (fun i => start+r*9216+i))

theorem flatten_map_perm {α β : Type} (xs : List α) (f g : α → List β)
    (h : ∀x∈xs, (f x).Perm (g x)) :
    (xs.map f).flatten.Perm (xs.map g).flatten := by
  induction xs with
  | nil => exact .refl _
  | cons a xs ih =>
    simp only [List.map_cons,List.flatten_cons]
    exact (h a (by simp)).append (ih (by intro x hx; exact h x (by simp [hx])))

theorem roundIndices_exact (start count : Nat) :
    (roundIndices start count).flatten.Perm (List.range' start count) := by
  have hp : (roundIndices start count).flatten.Perm
      ((blocks count 9216 ((count+9215)/9216)).flatten.map (fun i=>start+i)) := by
    unfold roundIndices blocks
    rw [List.map_flatten,List.map_map]
    apply flatten_map_perm
    intro r hr
    have h := (fineVectorIndices_exact (min 9216 (count-r*9216))).map
      (fun i=>start+r*9216+i)
    have he : (List.range (min 9216 (count-r*9216))).map (fun i=>start+r*9216+i) =
        (List.range' (r*9216) (min 9216 (count-r*9216))).map (fun i=>start+i) := by
      simp only [List.range'_eq_map_range,List.map_map]
      congr 1
      funext i
      simp only [Function.comp_apply]; omega
    rw [he] at h
    exact h
  rw [blocks_flatten] at hp
  have hc : count ≤ (count+9215)/9216*9216 := by omega
  rw [Nat.min_eq_left hc] at hp
  simpa only [List.range'_eq_map_range] using hp

/-- Actual index queues of every source subCTA and every 9216-record round. -/
def indexPrograms (count ctas : Nat) : List (List Nat) :=
  ((List.range ctas).map (fun sub => roundIndices (sub*fineChunk count ctas)
    (min (fineChunk count ctas) (count-sub*fineChunk count ctas)))).flatten

theorem indexPrograms_exact (count ctas : Nat) (hc : ctas=8 ∨ ctas=16) :
    (indexPrograms count ctas).flatten.Perm (List.range count) := by
  unfold indexPrograms
  rw [List.flatten_flatten]
  have h := flatten_map_perm (List.range ctas)
    (fun sub => (roundIndices (sub*fineChunk count ctas)
      (min (fineChunk count ctas) (count-sub*fineChunk count ctas))).flatten)
    (fun sub => List.range' (sub*fineChunk count ctas)
      (min (fineChunk count ctas) (count-sub*fineChunk count ctas)))
    (by intro sub hs; exact roundIndices_exact _ _)
  simp only [List.map_map] at *
  have he : (blocks count (fineChunk count ctas) ctas).flatten=List.range count := by
    rw [blocks_flatten]
    by_cases hz : count=0
    · simp [hz]
    · have hh := fineChunk_covers count ctas hc (by omega)
      rw [Nat.mul_comm] at hh
      exact congrArg List.range (Nat.min_eq_left hh.2.1)
  exact h.trans (List.Perm.of_eq he)

/-- Literal 256 thread queues in each fixed subCTA round. -/
def literalRound (start count : Nat) : List (List Nat) :=
  (threadPrograms count).map (List.map (fun i=>start+i))

theorem literalRound_exact (start count : Nat) :
    (literalRound start count).flatten.Perm (List.range' start count) := by
  unfold literalRound
  rw [←List.map_flatten]
  simpa only [List.range'_eq_map_range] using
    (threadPrograms_exact count).map (fun i=>start+i)

def sourceRoundPrograms (start count : Nat) : List (List Nat) :=
  (List.range ((count+9215)/9216)).flatMap (fun r =>
    literalRound (start+r*9216) (min 9216 (count-r*9216)))

theorem sourceRoundPrograms_exact (start count : Nat) :
    (sourceRoundPrograms start count).flatten.Perm (List.range' start count) := by
  unfold sourceRoundPrograms
  rw [List.flatMap_def,List.flatten_flatten]
  simp only [List.map_map]
  have h := flatten_map_perm (List.range ((count+9215)/9216))
    (fun r=>(literalRound (start+r*9216) (min 9216 (count-r*9216))).flatten)
    (fun r=>List.range' (start+r*9216) (min 9216 (count-r*9216)))
    (by intro r hr; exact literalRound_exact _ _)
  have he : ((List.range ((count+9215)/9216)).map (fun r =>
      List.range' (start+r*9216) (min 9216 (count-r*9216)))).flatten =
      List.range' start count := by
    have hh := blocks_flatten count 9216 ((count+9215)/9216)
    have hc : count≤(count+9215)/9216*9216 := by omega
    rw [Nat.min_eq_left hc] at hh
    have ht := congrArg (List.map (fun i=>start+i)) hh
    rw [List.map_flatten] at ht
    unfold blocks at ht
    simp only [List.map_map,List.range'_eq_map_range,Function.comp_def,Nat.add_assoc] at *
    exact ht
  simpa only [Function.comp_def] using h.trans (List.Perm.of_eq he)

def sourceIndexPrograms (count ctas : Nat) : List (List Nat) :=
  (List.range ctas).flatMap (fun sub=>sourceRoundPrograms (sub*fineChunk count ctas)
    (min (fineChunk count ctas) (count-sub*fineChunk count ctas)))

theorem sourceIndexPrograms_exact (count ctas : Nat) (hc : ctas=8 ∨ ctas=16) :
    (sourceIndexPrograms count ctas).flatten.Perm (List.range count) := by
  unfold sourceIndexPrograms
  rw [List.flatMap_def,List.flatten_flatten]
  simp only [List.map_map]
  have h := flatten_map_perm (List.range ctas)
    (fun sub=>(sourceRoundPrograms (sub*fineChunk count ctas)
      (min (fineChunk count ctas) (count-sub*fineChunk count ctas))).flatten)
    (fun sub=>List.range' (sub*fineChunk count ctas)
      (min (fineChunk count ctas) (count-sub*fineChunk count ctas)))
    (by intro sub hs; exact sourceRoundPrograms_exact _ _)
  have he : (blocks count (fineChunk count ctas) ctas).flatten=List.range count := by
    rw [blocks_flatten]
    by_cases hz : count=0
    · simp [hz]
    · have hh := (fineChunk_covers count ctas hc (by omega)).2.1
      rw [Nat.mul_comm] at hh
      rw [Nat.min_eq_left hh]
  simpa only [Function.comp_def] using h.trans (List.Perm.of_eq he)

/-- Values loaded from the physical coarse prefix, preserving duplicate records. -/
def programs {α : Type} [Inhabited α] (records : List α) (ctas : Nat) : List (List α) :=
  (sourceIndexPrograms records.length ctas).map (List.map (fun i=>records[i]!))

theorem range_lookup {α : Type} [Inhabited α] (records : List α) :
    (List.range records.length).map (fun i=>records[i]!)=records := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp only [List.getElem_map,List.getElem_range]
    simp [h₂]

theorem programs_exact {α : Type} [Inhabited α] (records : List α) (ctas : Nat)
    (hc : ctas=8 ∨ ctas=16) : (programs records ctas).flatten.Perm records := by
  unfold programs
  rw [←List.map_flatten]
  have h := (sourceIndexPrograms_exact records.length ctas hc).map (fun i=>records[i]!)
  rw [range_lookup] at h
  exact h

/-- A single shared fine execution; destination filtering is applied to its
actual input records, not to independently regenerated per-segment programs. -/
def transportedPrograms (records : List Nat) (ctas : Nat) (transport : Nat → Option Nat) :
    List (List Nat) := (programs records ctas).map (List.filterMap transport)

theorem completed_output_transport (controls : FixedBufferControls) (records : List Nat)
    (ctas : Nat) (transport : Nat → Option Nat) (hc : ctas=8 ∨ ctas=16)
    (hd : controls.Completed (transportedPrograms records ctas transport)) :
    (controls.output (transportedPrograms records ctas transport)).written.Perm
      (records.filterMap transport) := by
  have h := controls.conserves _ hd
  unfold transportedPrograms at h
  rw [←List.filterMap_flatten] at h
  exact h.trans ((programs_exact records ctas hc).filterMap transport)

/-- SubCTA and round offsets meet the uint4 alignment requirement. -/
theorem round_alignment (count ctas sub round : Nat) (hc : ctas=8 ∨ ctas=16)
    (hp : 0<count) : (sub*fineChunk count ctas+9216*round)%4=0 := by
  have h := (fineChunk_covers count ctas hc hp).2.2
  simp [Nat.add_mod,Nat.mul_mod,h]

open Gilbreath.WorkDistribution

/-- The physical reservation stream of the fixed fine rounds. No dynamic CTA
work queue is introduced: round identifiers are the fixed indexPrograms list. -/
def fixedOutput (records : List Nat) (ctas bufCap cap : Nat)
    (actions : List FlushAction) : Global Nat :=
  let batches := (programs records ctas).map (roundBatches bufCap)
  reserveBatches cap (emitRun (flushChoices actions) batches).2 ⟨0,[],false⟩

def FixedCompleted (records : List Nat) (ctas bufCap : Nat)
    (actions : List FlushAction) : Prop :=
  ∀i, i<(programs records ctas).length →
    i∈(flushRun actions ⟨(programs records ctas).map (roundBatches bufCap),[]⟩).finished

theorem fixedOutput_exact (records : List Nat) (ctas bufCap cap : Nat)
    (actions : List FlushAction) (hc : ctas=8 ∨ ctas=16)
    (hd : FixedCompleted records ctas bufCap actions)
    (ho : (fixedOutput records ctas bufCap cap actions).overflow=false) :
    (fixedOutput records ctas bufCap cap actions).written.Perm records := by
  have hs := completed_flush_interleaving actions
    ((programs records ctas).map (roundBatches bufCap)) (by
      simpa only [List.length_map,FixedCompleted] using hd)
  have h := buffer_pipeline_exact bufCap cap (programs records ctas)
    (emitRun (flushChoices actions) ((programs records ctas).map (roundBatches bufCap))).2 hs ho
  exact h.trans (programs_exact records ctas hc)

/-- Segment observation of ONE completed shared fine output. The output is
computed before selecting a segment, so this does not execute a scan per segment. -/
theorem fixedOutput_projection (records : List Nat) (ctas bufCap cap : Nat)
    (actions : List FlushAction) (transport : Nat → Option Nat)
    (hc : ctas=8 ∨ ctas=16) (hd : FixedCompleted records ctas bufCap actions)
    (ho : (fixedOutput records ctas bufCap cap actions).overflow=false) :
    ((fixedOutput records ctas bufCap cap actions).written.filterMap transport).Perm
      (records.filterMap transport) :=
  (fixedOutput_exact records ctas bufCap cap actions hc hd ho).filterMap transport

/-- Shared physical fine output, observed at arbitrary destinations afterward. -/
theorem completed_shared_projection (controls : FixedBufferControls) (records : List Nat)
    (ctas : Nat) (transport : Nat → Option Nat) (hc : ctas=8 ∨ ctas=16)
    (hd : controls.Completed (programs records ctas)) :
    ((controls.output (programs records ctas)).written.filterMap transport).Perm
      (records.filterMap transport) :=
  ((controls.conserves _ hd).trans (programs_exact records ctas hc)).filterMap transport

/-- Independent source coarse buckets, each with its own 8/16 subCTAs. -/
def programsBuckets (buckets : List (List Nat)) (ctas : Nat) : List (List Nat) :=
  buckets.flatMap (fun records=>programs records ctas)

theorem programsBuckets_exact (buckets : List (List Nat)) (ctas : Nat)
    (hc : ctas=8 ∨ ctas=16) :
    (programsBuckets buckets ctas).flatten.Perm buckets.flatten := by
  unfold programsBuckets
  rw [List.flatMap_def,List.flatten_flatten]
  simp only [List.map_map]
  simpa [Function.comp_def] using flatten_map_perm buckets (fun records=>(programs records ctas).flatten) (fun records=>records) (by intro records hr; exact programs_exact records ctas hc)

theorem completed_shared_buckets_projection (controls : FixedBufferControls)
    (buckets : List (List Nat)) (ctas : Nat) (transport : Nat → Option Nat)
    (hc : ctas=8 ∨ ctas=16) (hd : controls.Completed (programsBuckets buckets ctas)) :
    ((controls.output (programsBuckets buckets ctas)).written.filterMap transport).Perm
      (buckets.flatten.filterMap transport) :=
  ((controls.conserves _ hd).trans (programsBuckets_exact buckets ctas hc)).filterMap transport

end Gilbreath.FineScatterExecution
