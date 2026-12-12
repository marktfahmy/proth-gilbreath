import Gilbreath.GpuSieveExecution

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace Gilbreath.WorkDistribution
open Gilbreath.Phase1.Buckets

/-- Source fixed-prime loop: visit pi, then pi+=stride, until pi reaches end. -/
def strideLoop (finish stride : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, cursor => if cursor<finish then cursor::strideLoop finish stride fuel (cursor+stride) else []

theorem strideLoop_mem (finish stride fuel cursor i : Nat) :
    i∈strideLoop finish stride fuel cursor ↔ ∃k, k<fuel ∧ i=cursor+stride*k ∧ i<finish := by
  induction fuel generalizing cursor with
  | zero => simp [strideLoop]
  | succ fuel ih =>
    simp only [strideLoop]
    split
    · rename_i hc
      rw [List.mem_cons,ih]
      constructor
      · rintro (he | ⟨k,hk,he,hi⟩)
        · exact ⟨0,by omega,by simpa using he,by omega⟩
        · exact ⟨k+1,by omega,by simpa [Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using he,hi⟩
      · rintro ⟨k,hk,he,hi⟩
        cases k with
        | zero => exact Or.inl (by simpa using he)
        | succ k => exact Or.inr ⟨k,by omega,by simpa [Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using he,hi⟩
    · rename_i hc
      simp only [List.not_mem_nil,false_iff]
      rintro ⟨k,hk,he,hi⟩
      omega

theorem strideLoop_full (finish stride cursor i : Nat) (hs : 0<stride) :
    i∈strideLoop finish stride finish cursor ↔ ∃k, i=cursor+stride*k ∧ i<finish := by
  rw [strideLoop_mem]
  constructor
  · rintro ⟨k,_,he,hi⟩; exact ⟨k,he,hi⟩
  · rintro ⟨k,he,hi⟩
    have hm := Nat.mul_le_mul_right k hs
    simp only [Nat.one_mul] at hm
    exact ⟨k,by omega,he,hi⟩

theorem strideLoop_sorted (finish stride fuel cursor : Nat) (hs : 0<stride) :
    (strideLoop finish stride fuel cursor).Pairwise (·<·) := by
  induction fuel generalizing cursor with
  | zero => simp [strideLoop]
  | succ fuel ih =>
    simp only [strideLoop]
    split
    · rw [List.pairwise_cons]
      refine ⟨?_,ih _⟩
      intro i hi
      obtain ⟨k,_,he,_⟩ := (strideLoop_mem _ _ _ _ _).mp hi
      omega
    · simp

/-- Medium: owner=sub_cta*256+tid. Huge: owner=blockIdx*256+tid.
Both source loops use the same owner/stride partition. -/
def fixedPrograms (begin finish owners : Nat) : List (List Nat) :=
  (List.range owners).map (fun owner => strideLoop finish owners finish (begin+owner))

theorem fixed_owner (begin owners i : Nat) (hs : 0<owners) (hi : begin≤i) :
    ∃ owner, owner<owners ∧ (∃k, i=begin+owner+owners*k) ∧
      ∀ other, other<owners → (∃k, i=begin+other+owners*k) → other=owner := by
  refine ⟨(i-begin)%owners,Nat.mod_lt _ hs,⟨(i-begin)/owners,?_⟩,?_⟩
  · have he := Nat.mod_add_div (i-begin) owners
    omega
  · intro owner hb ho
    obtain ⟨k,he⟩ := ho
    have hm : (i-begin)%owners=owner := by
      have hx : i-begin=owner+owners*k := by omega
      rw [hx,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb]
    exact hm.symm

theorem fixedPrograms_mem (begin finish owners i : Nat) (hs : 0<owners) :
    i∈(fixedPrograms begin finish owners).flatten ↔ begin≤i ∧ i<finish := by
  simp only [fixedPrograms,List.mem_flatten,List.mem_map]
  constructor
  · rintro ⟨program,⟨owner,ho,rfl⟩,hi⟩
    obtain ⟨k,he,hf⟩ := (strideLoop_full finish owners (begin+owner) i hs).mp hi
    exact ⟨by omega,hf⟩
  · rintro ⟨hb,hf⟩
    obtain ⟨owner,ho,⟨k,he⟩,_⟩ := fixed_owner begin owners i hs hb
    refine ⟨strideLoop finish owners finish (begin+owner),⟨owner,List.mem_range.mpr ho,rfl⟩,?_⟩
    exact (strideLoop_full _ _ _ _ hs).mpr ⟨k,he,hf⟩

/-- Source deferred phaseB: exhausting the suffix does not exhaust the prime. -/
structure TwoPhase (α : Type) where
  suffix : List α
  phaseB : List α
  deriving Repr

def phasePop (p : TwoPhase α) : Option (α × TwoPhase α) :=
  match p.suffix with
  | h::t => some (h,⟨t,p.phaseB⟩)
  | [] => match p.phaseB with
    | h::t => some (h,⟨[],t⟩)
    | [] => none

theorem phasePop_done (p : TwoPhase α) : phasePop p=none ↔ p.suffix=[] ∧ p.phaseB=[] := by
  cases p with
  | mk a b => cases a <;> cases b <;> simp [phasePop]

theorem phasePop_split (p : TwoPhase α) (h : α) (next : TwoPhase α)
    (hp : phasePop p=some (h,next)) : p.suffix++p.phaseB=h::(next.suffix++next.phaseB) := by
  cases p with
  | mk a b => cases a <;> cases b <;> simp [phasePop] at hp <;> rcases hp with ⟨rfl,rfl⟩ <;> rfl

/-- Indexed thread-head pop; invalid/empty selected lanes make no store. -/
def popAt : Nat → List (List α) → Option (α × List (List α))
  | _, [] => none
  | 0, []::_ => none
  | 0, (h::t)::rest => some (h,t::rest)
  | i+1, q::rest => (popAt i rest).map (fun result => (result.1,q::result.2))

theorem popAt_split (i : Nat) (queues : List (List α)) (h : α) (next : List (List α))
    (hp : popAt i queues=some (h,next)) :
    ∃ before tail after, queues=before++(h::tail)::after ∧ next=before++tail::after := by
  induction i generalizing queues next with
  | zero =>
    cases queues with
    | nil => contradiction
    | cons q rest =>
      cases q with
      | nil => contradiction
      | cons a tail =>
        simp only [popAt,Option.some.injEq,Prod.mk.injEq] at hp
        rcases hp with ⟨rfl,rfl⟩
        exact ⟨[],tail,rest,rfl,rfl⟩
  | succ i ih =>
    cases queues with
    | nil => contradiction
    | cons q rest =>
      cases he : popAt i rest with
      | none => simp [popAt,he] at hp
      | some result =>
        rcases result with ⟨a,tail⟩
        simp only [popAt,he,Option.map_some,Option.some.injEq,Prod.mk.injEq] at hp
        rcases hp with ⟨rfl,rfl⟩
        obtain ⟨before,qt,after,hq,hn⟩ := ih rest tail he
        exact ⟨q::before,qt,after,by simp [hq],by simp [hn]⟩

def emitRun : List Nat → List (List α) → List (List α) × List α
  | [], queues => (queues,[])
  | i::choices, queues =>
    match popAt i queues with
    | none => emitRun choices queues
    | some (h,next) => let result := emitRun choices next; (result.1,h::result.2)

theorem empty_queues_eq (queues : List (List α)) (h : queues.all List.isEmpty=true) :
    queues=List.replicate queues.length [] := by
  induction queues with
  | nil => rfl
  | cons q rest ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    have hq : q=[] := List.isEmpty_iff.mp h.1
    rw [hq]
    change []::rest=[]::List.replicate rest.length []
    exact congrArg (List.cons []) (ih h.2)

/-- Completion of an executed indexed-pop program derives Interleaves; it is
not an assumed output permutation or desired hit-set certificate. -/
theorem emitRun_complete (choices : List Nat) (queues : List (List α))
    (hdone : (emitRun choices queues).1.all List.isEmpty=true) :
    Interleaves queues (emitRun choices queues).2 := by
  induction choices generalizing queues with
  | nil =>
    have he := empty_queues_eq queues hdone
    have hh : Interleaves (List.replicate queues.length ([] : List α)) [] := Interleaves.done queues.length
    rw [←he] at hh
    exact hh
  | cons i choices ih =>
    cases he : popAt i queues with
    | none => simpa only [emitRun,he] using ih queues (by simpa only [emitRun,he] using hdone)
    | some result =>
      rcases result with ⟨h,next⟩
      have hn := ih next (by simpa only [emitRun,he] using hdone)
      obtain ⟨before,tail,after,hq,hnext⟩ := popAt_split i queues h next he
      rw [hnext] at hn
      simp only [emitRun,he]
      rw [hq,hnext]
      exact Interleaves.step before after h tail _ hn

theorem range_nodup (n : Nat) : (List.range n).Nodup := by
  apply List.Pairwise.imp (R:=(·<·)) (by intro a b h; omega)
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  simpa using hij

theorem rangePrime_nodup (start count : Nat) : (List.range' start count).Nodup := by
  apply List.Pairwise.imp (R:=(·<·)) (by intro a b h; omega)
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  simp only [List.getElem_range',Nat.one_mul]
  omega

theorem fixedPrograms_nodup (begin finish owners : Nat) (hs : 0<owners) :
    (fixedPrograms begin finish owners).flatten.Nodup := by
  change ((List.range owners).flatMap (fun owner => strideLoop finish owners finish (begin+owner))).Nodup
  unfold List.Nodup
  rw [List.pairwise_flatMap]
  refine ⟨?_,?_⟩
  · intro owner _
    exact (strideLoop_sorted finish owners finish (begin+owner) hs).imp (by intro a b hab; omega)
  · have hr : (List.range owners).Pairwise (·≠·) := range_nodup owners
    apply hr.imp_of_mem
    intro a b ha hb hab x hx y hy heq
    have ha' := List.mem_range.mp ha
    have hb' := List.mem_range.mp hb
    obtain ⟨k,hx,_⟩ := (strideLoop_full finish owners (begin+a) x hs).mp hx
    obtain ⟨l,hy,_⟩ := (strideLoop_full finish owners (begin+b) y hs).mp hy
    subst y
    have hma : (x-begin)%owners=a := by
      have he : x-begin=a+owners*k := by omega
      rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha']
    have hmb : (x-begin)%owners=b := by
      have he : x-begin=b+owners*l := by omega
      rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb']
    exact hab (by omega)

theorem fixedPrograms_exact (begin finish owners : Nat) (hs : 0<owners) :
    (fixedPrograms begin finish owners).flatten.Perm (List.range' begin (finish-begin)) := by
  apply (List.perm_ext_iff_of_nodup (fixedPrograms_nodup _ _ _ hs) (rangePrime_nodup _ _)).mpr
  intro i
  rw [fixedPrograms_mem _ _ _ _ hs,List.mem_range']
  constructor
  · rintro ⟨hb,hf⟩; exact ⟨i-begin,by omega,by omega⟩
  · rintro ⟨k,hk,rfl⟩; simp only [Nat.one_mul] at *; omega

def phaseTrace : Nat → TwoPhase α → List α
  | 0,_ => []
  | fuel+1,p => match phasePop p with
    | none => []
    | some (h,next) => h::phaseTrace fuel next

theorem phaseTrace_exact (fuel : Nat) (p : TwoPhase α)
    (hf : (p.suffix++p.phaseB).length≤fuel) : phaseTrace fuel p=p.suffix++p.phaseB := by
  induction fuel generalizing p with
  | zero =>
    have he : p.suffix++p.phaseB=[] := List.eq_nil_of_length_eq_zero (by omega)
    exact he.symm
  | succ fuel ih =>
    cases he : phasePop p with
    | none =>
      obtain ⟨ha,hb⟩ := (phasePop_done p).mp he
      simp [phaseTrace,he,ha,hb]
    | some result =>
      rcases result with ⟨h,next⟩
      have hs := phasePop_split p h next he
      have hn : (next.suffix++next.phaseB).length≤fuel := by rw [hs,List.length_cons] at hf; omega
      rw [hs]
      simpa only [phaseTrace,he] using congrArg (List.cons h) (ih next hn)

/-- Atomic work_ctr projection, retaining returned old counter and per-CTA halt.
Ready is false while any source thread still has suffix OR deferred-prefix work. -/
structure Claims where
  issued : Nat
  halted : List Nat
  deriving Repr

def oldCounter (s : Claims) : Nat := s.issued*256

def claimStep (numPrimes ctas actor : Nat) (ready : Bool) (s : Claims) : Claims :=
  if actor<ctas ∧ actor∉s.halted ∧ ready=true then
    ⟨s.issued+1,if oldCounter s<numPrimes then s.halted else s.halted++[actor]⟩
  else s

def claimRun (numPrimes ctas : Nat) : List (Nat × Bool) → Claims → Claims
  | [],s => s
  | (actor,ready)::rest,s => claimRun numPrimes ctas rest (claimStep numPrimes ctas actor ready s)

def batchCount (numPrimes : Nat) : Nat := (numPrimes+255)/256

def ClaimsInvariant (numPrimes ctas : Nat) (s : Claims) : Prop :=
  s.halted.Nodup ∧ (∀actor∈s.halted,actor<ctas) ∧
    s.issued=min s.issued (batchCount numPrimes)+s.halted.length

theorem claimStep_invariant (numPrimes ctas actor : Nat) (ready : Bool) (s : Claims)
    (hs : ClaimsInvariant numPrimes ctas s) :
    ClaimsInvariant numPrimes ctas (claimStep numPrimes ctas actor ready s) := by
  unfold claimStep
  split
  · rename_i ha
    unfold oldCounter
    split
    · rename_i hv
      refine ⟨hs.1,hs.2.1,?_⟩
      change s.issued+1=min (s.issued+1) (batchCount numPrimes)+s.halted.length
      have he := hs.2.2
      unfold batchCount at he ⊢
      omega
    · rename_i ht
      refine ⟨?_,?_,?_⟩
      · exact List.nodup_append.mpr ⟨hs.1,by simp,by intro a ha' b hb he; have hab : a=actor := he.trans (by simpa using hb); exact ha.2.1 (hab ▸ ha')⟩
      · intro a hm
        rcases List.mem_append.mp hm with hm | hm
        · exact hs.2.1 a hm
        · simp only [List.mem_singleton] at hm; subst a; exact ha.1
      · change s.issued+1=min (s.issued+1) (batchCount numPrimes)+(s.halted++[actor]).length
        simp only [List.length_append,List.length_singleton]
        have he := hs.2.2
        unfold batchCount at *
        omega
  · exact hs

theorem claimRun_invariant (numPrimes ctas : Nat) (actions : List (Nat × Bool)) (s : Claims)
    (hs : ClaimsInvariant numPrimes ctas s) :
    ClaimsInvariant numPrimes ctas (claimRun numPrimes ctas actions s) := by
  induction actions generalizing s with
  | nil => exact hs
  | cons a rest ih => exact ih _ (claimStep_invariant _ _ a.1 a.2 s hs)

theorem halted_count_bound (numPrimes ctas : Nat) (s : Claims)
    (hs : ClaimsInvariant numPrimes ctas s) : s.halted.length≤ctas := by
  have hsub : s.halted⊆List.range ctas := by intro a ha; exact List.mem_range.mpr (hs.2.1 a ha)
  simpa only [List.length_range] using hs.1.length_le_of_subset hsub

theorem issued_claim_bound (numPrimes ctas : Nat) (s : Claims)
    (hs : ClaimsInvariant numPrimes ctas s) : s.issued≤batchCount numPrimes+ctas := by
  have hh := halted_count_bound numPrimes ctas s hs
  have he := hs.2.2
  omega

theorem completed_claim_count (numPrimes ctas : Nat) (s : Claims) (hc : 0<ctas)
    (hs : ClaimsInvariant numPrimes ctas s) (hd : ∀actor,actor<ctas → actor∈s.halted) :
    s.issued=batchCount numPrimes+ctas := by
  have he : s.halted.length=ctas := by
    have hl := halted_count_bound numPrimes ctas s hs
    have hr : List.range ctas⊆s.halted := by intro a ha; exact hd a (List.mem_range.mp ha)
    have hh : (List.range ctas).Nodup := range_nodup ctas
    have hg := hh.length_le_of_subset hr
    simp only [List.length_range] at hg
    omega
  have hi := hs.2.2
  omega

theorem fresh_claims_invariant (numPrimes ctas : Nat) : ClaimsInvariant numPrimes ctas ⟨0,[]⟩ := by
  simp [ClaimsInvariant]

theorem source_claim_counter_u32 (numPrimes ctas : Nat) (actions : List (Nat × Bool))
    (hp : numPrimes≤266667760) (hc : ctas≤528) :
    oldCounter (claimRun numPrimes ctas actions ⟨0,[]⟩)<2^32 := by
  have hi := claimRun_invariant numPrimes ctas actions ⟨0,[]⟩ (fresh_claims_invariant _ _)
  have hb := issued_claim_bound numPrimes ctas _ hi
  exact work_counter_bound numPrimes ctas _ hp hc hb

def batchIndices (numPrimes batch : Nat) : List Nat :=
  List.range' (batch*256) (min 256 (numPrimes-batch*256))

theorem batchIndices_mem (numPrimes batch i : Nat) :
    i∈batchIndices numPrimes batch ↔ batch*256≤i ∧ i<(batch+1)*256 ∧ i<numPrimes := by
  simp only [batchIndices,List.mem_range']
  constructor
  · rintro ⟨k,hk,rfl⟩
    simp only [Nat.one_mul] at *
    omega
  · rintro ⟨hb,hb',hi⟩
    exact ⟨i-batch*256,by omega,by omega⟩

def dynamicPrograms (numPrimes issued : Nat) : List (List Nat) :=
  (List.range (min issued (batchCount numPrimes))).map (batchIndices numPrimes)

theorem dynamicPrograms_complete (numPrimes issued i : Nat) (hs : batchCount numPrimes≤issued) :
    i∈(dynamicPrograms numPrimes issued).flatten ↔ i<numPrimes := by
  simp only [dynamicPrograms,List.mem_flatten,List.mem_map]
  constructor
  · rintro ⟨program,⟨b,hb,rfl⟩,hi⟩
    exact ((batchIndices_mem _ _ _).mp hi).2.2
  · intro hi
    refine ⟨batchIndices numPrimes (i/256),⟨i/256,List.mem_range.mpr ?_,rfl⟩,?_⟩
    · unfold batchCount at *
      omega
    · exact (batchIndices_mem _ _ _).mpr ⟨by omega,by omega,hi⟩

theorem dynamicPrograms_nodup (numPrimes issued : Nat) :
    (dynamicPrograms numPrimes issued).flatten.Nodup := by
  change ((List.range (min issued (batchCount numPrimes))).flatMap (batchIndices numPrimes)).Nodup
  unfold List.Nodup
  rw [List.pairwise_flatMap]
  refine ⟨by intro b _; exact rangePrime_nodup _ _,?_⟩
  apply (range_nodup (min issued (batchCount numPrimes))).imp
  intro a b hab x hx y hy he
  have hx := (batchIndices_mem _ _ _).mp hx
  have hy := (batchIndices_mem _ _ _).mp hy
  subst y
  exact hab (by omega)

theorem dynamicPrograms_exact (numPrimes issued : Nat) (hs : batchCount numPrimes≤issued) :
    (dynamicPrograms numPrimes issued).flatten.Perm (List.range numPrimes) := by
  apply (List.perm_ext_iff_of_nodup (dynamicPrograms_nodup _ _) (range_nodup _)).mpr
  intro i
  rw [dynamicPrograms_complete _ _ _ hs,List.mem_range]

theorem completed_dynamic_ownership (numPrimes ctas : Nat) (actions : List (Nat × Bool))
    (hc : 0<ctas)
    (hd : ∀actor,actor<ctas → actor∈(claimRun numPrimes ctas actions ⟨0,[]⟩).halted) :
    (dynamicPrograms numPrimes (claimRun numPrimes ctas actions ⟨0,[]⟩).issued).flatten.Perm (List.range numPrimes) := by
  have hi := claimRun_invariant numPrimes ctas actions ⟨0,[]⟩ (fresh_claims_invariant _ _)
  have he := completed_claim_count numPrimes ctas _ hc hi hd
  apply dynamicPrograms_exact
  omega

/-- Exact cooperative claim guard, including suffix-exhausted/prefix-pending states. -/
def allPhasesDone (phases : List (TwoPhase α)) : Bool :=
  phases.all (fun p => (phasePop p).isNone)

theorem allPhasesDone_iff (phases : List (TwoPhase α)) :
    allPhasesDone phases=true ↔ ∀p∈phases,p.suffix=[] ∧ p.phaseB=[] := by
  simp only [allPhasesDone,List.all_eq_true,Option.isNone_iff_eq_none,phasePop_done]

theorem deferred_phase_blocks_claim (numPrimes ctas actor : Nat) (s : Claims)
    (phases : List (TwoPhase α)) (p : TwoPhase α) (hp : p∈phases) (hb : p.phaseB≠[]) :
    claimStep numPrimes ctas actor (allPhasesDone phases) s=s := by
  have hf : allPhasesDone phases=false := by
    cases he : allPhasesDone phases
    · rfl
    · exact False.elim (hb (((allPhasesDone_iff phases).mp he) p hp).2)
  simp only [claimStep,hf,Bool.false_eq_true,and_false,↓reduceIte]

theorem emitRun_resume (choices : List Nat) (queues : List (List α)) (tailEvents : List α)
    (ht : Interleaves (emitRun choices queues).1 tailEvents) :
    Interleaves queues ((emitRun choices queues).2++tailEvents) := by
  induction choices generalizing queues with
  | nil => exact ht
  | cons i choices ih =>
    cases he : popAt i queues with
    | none => simpa only [emitRun,he] using ih queues (by simpa only [emitRun,he] using ht)
    | some result =>
      rcases result with ⟨h,next⟩
      have hn := ih next (by simpa only [emitRun,he] using ht)
      obtain ⟨before,tail,after,hq,hnext⟩ := popAt_split i queues h next he
      rw [hnext] at hn
      simp only [emitRun,he,List.cons_append]
      rw [hq,hnext]
      exact Interleaves.step before after h tail _ hn

/-- Emitter choices grouped by actual CTA buffer flush barriers. -/
def emitRounds : List (List Nat) → List (List α) → List (List α) × List (List α)
  | [],queues => (queues,[])
  | choices::rest,queues =>
      let first := emitRun choices queues
      let later := emitRounds rest first.1
      (later.1,first.2::later.2)

theorem emitRounds_complete (choices : List (List Nat)) (queues : List (List α))
    (hd : (emitRounds choices queues).1.all List.isEmpty=true) :
    Interleaves queues (emitRounds choices queues).2.flatten := by
  induction choices generalizing queues with
  | nil =>
    have he := empty_queues_eq queues hd
    have hh : Interleaves (List.replicate queues.length ([] : List α)) [] := Interleaves.done queues.length
    rw [←he] at hh
    exact hh
  | cons first rest ih =>
    have hh := ih (emitRun first queues).1 (by exact hd)
    have he := emitRun_resume first queues _ hh
    exact he

/-- The execution-derived schedule uses arbitrary indexed emitter/reservation
choices, not a single serial witness. Completion is checked on pending queues. -/
def executionConfig (cfg : Gilbreath.GpuSieveExecution.Config) (ps : List Nat) (base : Nat)
    (emitterChoices : List (List Nat)) (reservationChoices : List Nat) : Gilbreath.GpuSieveExecution.Config :=
  let emitted := emitRounds emitterChoices (Gilbreath.GpuSieveExecution.bucketPrograms cfg ps base)
  let reservations := emitRun reservationChoices (emitted.2.map (roundBatches cfg.bufferCap))
  {cfg with rounds:=emitted.2,reservationOrder:=reservations.2}

theorem executionConfig_valid (cfg : Gilbreath.GpuSieveExecution.Config) (ps : List Nat) (base : Nat)
    (emitterChoices : List (List Nat)) (reservationChoices : List Nat)
    (he : (emitRounds emitterChoices (Gilbreath.GpuSieveExecution.bucketPrograms cfg ps base)).1.all List.isEmpty=true)
    (hr : (emitRun reservationChoices
      ((emitRounds emitterChoices (Gilbreath.GpuSieveExecution.bucketPrograms cfg ps base)).2.map
        (roundBatches cfg.bufferCap))).1.all List.isEmpty=true) :
    Gilbreath.GpuSieveExecution.ValidSchedule (executionConfig cfg ps base emitterChoices reservationChoices) ps base := by
  constructor
  · exact emitRounds_complete emitterChoices _ he
  · exact emitRun_complete reservationChoices _ hr

/-- Successful physical stores occupy the exact old-counter+i slots. -/
theorem reserve_physical_slot (cap : Nat) (records : List α) (s : Global α) (i : Nat)
    (hs : s.counter=s.written.length) (h : (reserve cap records s).overflow=false) :
    (reserve cap records s).written[s.counter+i]?=records[i]? := by
  rw [reserve_exact cap records s h,hs,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]

theorem reserveBatches_slots (cap : Nat) (batches : List (List α)) (s : Global α)
    (hs : s.counter=s.written.length) (h : (reserveBatches cap batches s).overflow=false) :
    (reserveBatches cap batches s).counter=(reserveBatches cap batches s).written.length := by
  rw [reserveBatches_counter,reserveBatches_exact _ _ _ h,List.length_append,hs]

/-- Records the old work-counter ordinal only when the source atomic executes. -/
def claimLog (numPrimes ctas : Nat) : List (Nat × Bool) → Claims → List Nat
  | [],_ => []
  | (actor,ready)::rest,s =>
    let next := claimStep numPrimes ctas actor ready s
    if next.issued=s.issued then claimLog numPrimes ctas rest next
    else s.issued::claimLog numPrimes ctas rest next

theorem claimStep_issued (numPrimes ctas actor : Nat) (ready : Bool) (s : Claims) :
    (claimStep numPrimes ctas actor ready s).issued=s.issued ∨
      (claimStep numPrimes ctas actor ready s).issued=s.issued+1 := by
  unfold claimStep
  split <;> simp

theorem claimRun_monotone (numPrimes ctas : Nat) (actions : List (Nat × Bool)) (s : Claims) :
    s.issued≤(claimRun numPrimes ctas actions s).issued := by
  induction actions generalizing s with
  | nil => exact Nat.le_refl _
  | cons a rest ih =>
    have hh := claimStep_issued numPrimes ctas a.1 a.2 s
    have hi := ih (claimStep numPrimes ctas a.1 a.2 s)
    change s.issued≤(claimRun numPrimes ctas rest (claimStep numPrimes ctas a.1 a.2 s)).issued
    omega

theorem claimLog_exact (numPrimes ctas : Nat) (actions : List (Nat × Bool)) (s : Claims) :
    claimLog numPrimes ctas actions s=
      List.range' s.issued ((claimRun numPrimes ctas actions s).issued-s.issued) := by
  induction actions generalizing s with
  | nil => simp [claimLog,claimRun]
  | cons a rest ih =>
    simp only [claimLog,claimRun]
    split
    · rename_i he
      rw [ih,he]
    · rename_i he
      have hs : (claimStep numPrimes ctas a.1 a.2 s).issued=s.issued+1 := by
        have hh := claimStep_issued numPrimes ctas a.1 a.2 s
        omega
      have hm := claimRun_monotone numPrimes ctas rest (claimStep numPrimes ctas a.1 a.2 s)
      rw [ih,hs]
      rw [show (claimRun numPrimes ctas rest (claimStep numPrimes ctas a.1 a.2 s)).issued-s.issued=
        ((claimRun numPrimes ctas rest (claimStep numPrimes ctas a.1 a.2 s)).issued-(s.issued+1))+1 by omega]
      rw [List.range'_succ]

theorem claimLog_fresh (numPrimes ctas : Nat) (actions : List (Nat × Bool)) :
    claimLog numPrimes ctas actions ⟨0,[]⟩=
      List.range (claimRun numPrimes ctas actions ⟨0,[]⟩).issued := by
  rw [claimLog_exact]
  simp only [Nat.sub_zero,List.range_eq_range']

def claimWork (numPrimes ctas : Nat) (actions : List (Nat × Bool)) : List Nat :=
  (claimLog numPrimes ctas actions ⟨0,[]⟩).flatMap (batchIndices numPrimes)

theorem allBatches_nodup (numPrimes count : Nat) :
    ((List.range count).flatMap (batchIndices numPrimes)).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_flatMap]
  refine ⟨by intro b _; exact rangePrime_nodup _ _,?_⟩
  apply (range_nodup count).imp
  intro a b hab x hx y hy he
  have hx := (batchIndices_mem _ _ _).mp hx
  have hy := (batchIndices_mem _ _ _).mp hy
  subst y
  exact hab (by omega)

/-- Exactly the source old-counter batches, including empty terminating claims,
not an assumed range of already complete prime programs. -/
theorem completed_claimWork_exact (numPrimes ctas : Nat) (actions : List (Nat × Bool))
    (hc : 0<ctas)
    (hd : ∀actor,actor<ctas → actor∈(claimRun numPrimes ctas actions ⟨0,[]⟩).halted) :
    (claimWork numPrimes ctas actions).Perm (List.range numPrimes) := by
  have hi := claimRun_invariant numPrimes ctas actions ⟨0,[]⟩ (fresh_claims_invariant _ _)
  have he := completed_claim_count numPrimes ctas _ hc hi hd
  unfold claimWork
  rw [claimLog_fresh]
  apply (List.perm_ext_iff_of_nodup (allBatches_nodup _ _) (range_nodup _)).mpr
  intro i
  simp only [List.mem_flatMap,List.mem_range]
  constructor
  · rintro ⟨b,hb,hm⟩
    exact ((batchIndices_mem _ _ _).mp hm).2.2
  · intro hii
    refine ⟨i/256,?_,(batchIndices_mem _ _ _).mpr ⟨by omega,by omega,hii⟩⟩
    unfold batchCount at he
    omega

theorem dynamic_lane_assignment (numPrimes batch i : Nat) :
    i∈batchIndices numPrimes batch ↔ ∃lane, lane<256 ∧ i=batch*256+lane ∧ i<numPrimes := by
  rw [batchIndices_mem]
  constructor
  · rintro ⟨hb,hb',hi⟩; exact ⟨i-batch*256,by omega,by omega,hi⟩
  · rintro ⟨lane,hl,rfl,hi⟩; omega

theorem source_batch_guard (begin finish offset lane : Nat) (hbf : begin≤finish) :
    begin+offset+lane<min (begin+offset+256) finish ↔
      lane<256 ∧ offset+lane<finish-begin := by omega

theorem fixed_cursor_increment_u32 (finish owners cursor : Nat)
    (hf : finish≤266667760) (ho : owners≤135168) (hc : cursor<finish) :
    cursor+owners<2^32 := by omega

/-- Cooperative source state: a CTA retains its last batch until every lane's
suffix and deferred prefix queue has drained. Queues are indexed by prime ordinal. -/
structure KernelState (α : Type) where
  claims : Claims
  current : Nat → Option Nat
  queues : Nat → List α

def batchReady (s : KernelState α) (actor : Nat) : Bool :=
  match s.current actor with
  | none => true
  | some batch => (List.range 256).all (fun lane => (s.queues (batch*256+lane)).isEmpty)

theorem batchReady_empty (s : KernelState α) (actor batch i : Nat)
    (hc : s.current actor=some batch) (hi : i/256=batch) (hr : batchReady s actor=true) :
    s.queues i=[] := by
  unfold batchReady at hr
  rw [hc] at hr
  have hh := (List.all_eq_true.mp hr) (i%256) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have he : batch*256+i%256=i := by omega
  rw [he] at hh
  exact List.isEmpty_iff.mp hh

def kernelClaim (numPrimes ctas actor : Nat) (s : KernelState α) : KernelState α :=
  if actor<ctas ∧ actor∉s.claims.halted ∧ batchReady s actor=true then
    ⟨claimStep numPrimes ctas actor (batchReady s actor) s.claims,
      (fun j => if j=actor then if oldCounter s.claims<numPrimes then some s.claims.issued else none
        else s.current j),s.queues⟩
  else s

def KernelInvariant (numPrimes ctas : Nat) (s : KernelState α) : Prop :=
  ClaimsInvariant numPrimes ctas s.claims ∧
  ∀i, i<numPrimes → i/256<s.claims.issued → s.queues i≠[] →
    ∃actor, actor<ctas ∧ actor∉s.claims.halted ∧ s.current actor=some (i/256)

theorem kernelClaim_invariant (numPrimes ctas actor : Nat) (s : KernelState α)
    (hs : KernelInvariant numPrimes ctas s) : KernelInvariant numPrimes ctas (kernelClaim numPrimes ctas actor s) := by
  unfold kernelClaim
  split
  · rename_i hg
    refine ⟨claimStep_invariant numPrimes ctas actor _ s.claims hs.1,?_⟩
    intro i hi hissued hqueue
    change i/256<(claimStep numPrimes ctas actor (batchReady s actor) s.claims).issued at hissued
    simp only [claimStep,ite_eq_left hg] at hissued ⊢
    by_cases hv : oldCounter s.claims<numPrimes
    · simp only [hv,↓reduceIte]
      by_cases ho : i/256<s.claims.issued
      · obtain ⟨a,ha,hn,hcur⟩ := hs.2 i hi ho hqueue
        have hne : a≠actor := by
          intro he
          subst a
          exact hqueue (batchReady_empty s actor (i/256) i hcur rfl hg.2.2)
        exact ⟨a,ha,hn,by simp [hne,hcur]⟩
      · have he : i/256=s.claims.issued := by omega
        exact ⟨actor,hg.1,hg.2.1,by simp [he]⟩
    · simp only [hv,↓reduceIte]
      have hb : i/256<s.claims.issued := by unfold oldCounter at hv; omega
      obtain ⟨a,ha,hn,hcur⟩ := hs.2 i hi hb hqueue
      have hne : a≠actor := by
        intro he
        subst a
        exact hqueue (batchReady_empty s actor (i/256) i hcur rfl hg.2.2)
      refine ⟨a,ha,?_,by simp [hne,hcur]⟩
      simp only [List.mem_append,List.mem_singleton,not_or]
      exact ⟨hn,hne⟩
  · exact hs

/-- Source per-lane emission consumes the current assigned prime's head only.
The last batch's out-of-range lanes never become active source primes. -/
def kernelEmit (numPrimes ctas actor lane : Nat) (s : KernelState α) : KernelState α :=
  if actor<ctas ∧ actor∉s.claims.halted ∧ lane<256 then
    match s.current actor with
    | none => s
    | some batch =>
      let index := batch*256+lane
      if index<numPrimes then
        ⟨s.claims,s.current,fun i => if i=index then (s.queues i).tail else s.queues i⟩
      else s
  else s

theorem kernelEmit_invariant (numPrimes ctas actor lane : Nat) (s : KernelState α)
    (hs : KernelInvariant numPrimes ctas s) : KernelInvariant numPrimes ctas (kernelEmit numPrimes ctas actor lane s) := by
  unfold kernelEmit
  split
  · split
    · exact hs
    · dsimp only
      split
      · refine ⟨hs.1,?_⟩
        intro i hi hb hqueue
        apply hs.2 i hi hb
        intro hz
        simp only [hz,List.tail_nil,ite_self] at hqueue
        exact hqueue rfl
      · exact hs
  · exact hs

inductive Action where
  | claim (actor : Nat)
  | emit (actor lane : Nat)
  deriving Repr

def kernelStep (numPrimes ctas : Nat) (action : Action) (s : KernelState α) : KernelState α :=
  match action with
  | .claim actor => kernelClaim numPrimes ctas actor s
  | .emit actor lane => kernelEmit numPrimes ctas actor lane s

def kernelRun (numPrimes ctas : Nat) : List Action → KernelState α → KernelState α
  | [],s => s
  | a::rest,s => kernelRun numPrimes ctas rest (kernelStep numPrimes ctas a s)

theorem kernelRun_invariant (numPrimes ctas : Nat) (actions : List Action) (s : KernelState α)
    (hs : KernelInvariant numPrimes ctas s) : KernelInvariant numPrimes ctas (kernelRun numPrimes ctas actions s) := by
  induction actions generalizing s with
  | nil => exact hs
  | cons a rest ih =>
    apply ih
    cases a with
    | claim actor => exact kernelClaim_invariant _ _ _ _ hs
    | emit actor lane => exact kernelEmit_invariant _ _ _ _ _ hs

def freshKernel (programs : Nat → List α) : KernelState α := ⟨⟨0,[]⟩,fun _=>none,programs⟩

theorem freshKernel_invariant (numPrimes ctas : Nat) (programs : Nat → List α) :
    KernelInvariant numPrimes ctas (freshKernel programs) := by
  refine ⟨fresh_claims_invariant _ _,?_⟩
  intro i hi hb hq
  change i/256<0 at hb
  omega

/-- Source termination of every CTA discharges all prime-program queue completion;
    it is not supplied as an exact-output or complete-interleaving premise. -/
theorem completed_kernel_queues (numPrimes ctas : Nat) (actions : List Action)
    (programs : Nat → List α) (hc : 0<ctas)
    (hd : ∀actor,actor<ctas → actor∈(kernelRun numPrimes ctas actions (freshKernel programs)).claims.halted) :
    ∀i, i<numPrimes → (kernelRun numPrimes ctas actions (freshKernel programs)).queues i=[] := by
  have hs := kernelRun_invariant numPrimes ctas actions (freshKernel programs) (freshKernel_invariant _ _ _)
  have he := completed_claim_count numPrimes ctas _ hc hs.1 hd
  intro i hi
  by_cases hq : (kernelRun numPrimes ctas actions (freshKernel programs)).queues i=[]
  · exact hq
  · have hb : i/256<(kernelRun numPrimes ctas actions (freshKernel programs)).claims.issued := by
      unfold batchCount at he
      omega
    obtain ⟨actor,ha,hn,hcur⟩ := hs.2 i hi hb hq
    exact False.elim (hn (hd actor ha))

def kernelIndex (numPrimes ctas : Nat) (action : Action) (s : KernelState α) : Option Nat :=
  match action with
  | .claim _ => none
  | .emit actor lane =>
    if actor<ctas ∧ actor∉s.claims.halted ∧ lane<256 then
      match s.current actor with
      | none => none
      | some batch => if batch*256+lane<numPrimes then some (batch*256+lane) else none
    else none

theorem kernelIndex_bound (numPrimes ctas : Nat) (action : Action) (s : KernelState α) (i : Nat)
    (hi : kernelIndex numPrimes ctas action s=some i) : i<numPrimes := by
  cases action with
  | claim _ => contradiction
  | emit actor lane =>
    simp only [kernelIndex] at hi
    split at hi
    · split at hi
      · contradiction
      · split at hi
        · have he := Option.some.inj hi
          omega
        · contradiction
    · contradiction

theorem kernelStep_queues (numPrimes ctas : Nat) (action : Action) (s : KernelState α) :
    (kernelStep numPrimes ctas action s).queues =
      match kernelIndex numPrimes ctas action s with
      | none => s.queues
      | some index => fun i => if i=index then (s.queues i).tail else s.queues i := by
  cases action with
  | claim actor =>
    simp only [kernelStep,kernelIndex]
    unfold kernelClaim
    split <;> rfl
  | emit actor lane =>
    simp only [kernelStep,kernelIndex,kernelEmit]
    split
    · cases hc : s.current actor with
      | none => rfl
      | some batch => simp only; split <;> rfl
    · rfl

def functionQueues (n : Nat) (f : Nat → List α) : List (List α) := (List.range n).map f

theorem functionQueues_succ (n : Nat) (f : Nat → List α) :
    functionQueues (n+1) f=f 0::functionQueues n (fun i=>f (i+1)) := by
  simp [functionQueues,List.range_succ_eq_map,List.map_map]

theorem popAt_functionQueues (n i : Nat) (f : Nat → List α) (h : α) (tail : List α)
    (hi : i<n) (hf : f i=h::tail) :
    popAt i (functionQueues n f)=some (h,functionQueues n (fun j=>if j=i then tail else f j)) := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    rw [functionQueues_succ]
    cases i with
    | zero =>
      rw [hf,popAt,functionQueues_succ]
      congr 2
    | succ i =>
      rw [popAt,ih i (fun j=>f (j+1)) (by omega) hf,Option.map_some,functionQueues_succ]
      congr 2 <;> simp

theorem emitRun_cons_state (i : Nat) (rest : List Nat) (queues : List (List α)) :
    (emitRun (i::rest) queues).1=(emitRun rest (emitRun [i] queues).1).1 := by
  cases he : popAt i queues <;> simp [emitRun,he]

theorem emitRun_single_state (n i : Nat) (f : Nat → List α) (hi : i<n) :
    (emitRun [i] (functionQueues n f)).1=
      functionQueues n (fun j=>if j=i then (f j).tail else f j) := by
  cases hf : f i with
  | nil =>
    have he : popAt i (functionQueues n f)=none := by
      clear hi
      induction i generalizing n f with
      | zero =>
        cases n with
        | zero => rfl
        | succ n => rw [functionQueues_succ,hf]; rfl
      | succ i ih =>
        cases n with
        | zero => rfl
        | succ n => rw [functionQueues_succ,popAt,ih n (fun j=>f (j+1)) hf]; rfl
    simp only [emitRun,he]
    apply congrArg (functionQueues n)
    funext j
    by_cases hj : j=i <;> simp [hj,hf]
  | cons h tail =>
    have he := popAt_functionQueues n i f h tail hi hf
    simp only [emitRun,he]
    apply congrArg (functionQueues n)
    funext j
    by_cases hj : j=i <;> simp [hj,hf]

def kernelChoices (numPrimes ctas : Nat) : List Action → KernelState α → List Nat
  | [],_ => []
  | action::rest,s =>
    match kernelIndex numPrimes ctas action s with
    | none => kernelChoices numPrimes ctas rest (kernelStep numPrimes ctas action s)
    | some i => i::kernelChoices numPrimes ctas rest (kernelStep numPrimes ctas action s)

theorem kernelChoices_remaining (numPrimes ctas : Nat) (actions : List Action) (s : KernelState α) :
    (emitRun (kernelChoices numPrimes ctas actions s) (functionQueues numPrimes s.queues)).1=
      functionQueues numPrimes (kernelRun numPrimes ctas actions s).queues := by
  induction actions generalizing s with
  | nil => rfl
  | cons a rest ih =>
    have hs := kernelStep_queues numPrimes ctas a s
    cases he : kernelIndex numPrimes ctas a s with
    | none =>
      simp only [kernelChoices,he,kernelRun]
      simp only [he] at hs
      rw [←hs]
      exact ih _
    | some i =>
      simp only [kernelChoices,he,kernelRun]
      rw [emitRun_cons_state,emitRun_single_state _ _ _ (kernelIndex_bound _ _ _ _ _ he)]
      simp only [he] at hs
      rw [←hs]
      exact ih _

/-- The source-completed CTA state derives the exact emitter interleaving from
actual actor/lane choices; no complete-Interleaves premise is supplied. -/
theorem completed_kernel_interleaving (numPrimes ctas : Nat) (actions : List Action)
    (programs : Nat → List α) (hc : 0<ctas)
    (hd : ∀actor,actor<ctas → actor∈(kernelRun numPrimes ctas actions (freshKernel programs)).claims.halted) :
    Interleaves (functionQueues numPrimes programs)
      (emitRun (kernelChoices numPrimes ctas actions (freshKernel programs))
        (functionQueues numPrimes programs)).2 := by
  apply emitRun_complete
  have hk := kernelChoices_remaining numPrimes ctas actions (freshKernel programs)
  change (emitRun (kernelChoices numPrimes ctas actions (freshKernel programs)) (functionQueues numPrimes programs)).1=_ at hk
  rw [hk]
  have hh := completed_kernel_queues numPrimes ctas actions programs hc hd
  simp only [functionQueues,List.all_map,List.all_eq_true,List.mem_range]
  intro i hi
  change ((kernelRun numPrimes ctas actions (freshKernel programs)).queues i).isEmpty=true
  rw [hh i hi]
  rfl

theorem functionQueues_list (queues : List (List α)) :
    functionQueues queues.length (fun i=>queues[i]!)=queues := by
  apply List.ext_getElem
  · simp [functionQueues]
  · intro i hi hj
    simp only [functionQueues,List.getElem_map,List.getElem_range]
    rw [getElem!_pos queues i hj]

theorem kernel_counter_u32 (numPrimes ctas : Nat) (actions : List Action)
    (programs : Nat → List α) (hp : numPrimes≤266667760) (hc : ctas≤528) :
    oldCounter (kernelRun numPrimes ctas actions (freshKernel programs)).claims<2^32 := by
  have hi := kernelRun_invariant numPrimes ctas actions (freshKernel programs) (freshKernel_invariant _ _ _)
  have hb := issued_claim_bound numPrimes ctas _ hi.1
  exact work_counter_bound numPrimes ctas _ hp hc hb

/-- Physical atomicAdd: it returns the old word and stores exactly old+256 on
an enabled source claim; the independently proved global bound forbids wrapping. -/
def atomicClaim32 (old : BitVec 32) : BitVec 32 × BitVec 32 := (old,old+256)

theorem atomicClaim32_exact (old : Nat) (h : old+256<2^32) :
    (atomicClaim32 (BitVec.ofNat 32 old)).1.toNat=old ∧
      (atomicClaim32 (BitVec.ofNat 32 old)).2.toNat=old+256 := by
  simp only [atomicClaim32,BitVec.toNat_add,BitVec.toNat_ofNat]
  change old%2^32=old ∧ (old%2^32+256)%2^32=old+256
  omega

theorem fixed_block_lane (blocks block lane : Nat) (hb : block<blocks) (hl : lane<256) :
    block*256+lane<blocks*256 ∧ (block*256+lane)/256=block ∧
      (block*256+lane)%256=lane := by omega

theorem medium_grid_partition (coarse ctas block lane : Nat) (hc : ctas=8 ∨ ctas=16)
    (hb : block<coarse*ctas) (hl : lane<256) :
    block/ctas<coarse ∧ block%ctas<ctas ∧ block=(block/ctas)*ctas+block%ctas ∧
      (block%ctas)*256+lane<ctas*256 := by
  rcases hc with rfl|rfl <;> omega

/-- Covers every vector read and every0..3-element source scalar tail once. -/
theorem fine_record_partition (count index : Nat) (hi : index<count) :
    (index/4<count/4 ∧ ∃owner iteration component,
      owner<256 ∧ component<4 ∧ index=4*(owner+256*iteration)+component) ∨
    (4*(count/4)≤index ∧ ∃owner,owner<4 ∧ index=4*(count/4)+owner) := by
  by_cases hv : index/4<count/4
  · left
    exact ⟨hv,index/4%256,index/4/256,index%4,by omega,by omega,by omega⟩
  · right
    exact ⟨by omega,index-4*(count/4),by omega,by omega⟩

/-- First half of ValidSchedule is discharged by actual indexed claim/emit
completion on the source bucket programs, rather than assumed as a premise. -/
theorem completed_bucket_emitter (cfg : Gilbreath.GpuSieveExecution.Config) (ps : List Nat)
    (base ctas : Nat) (actions : List Action) (hc : 0<ctas)
    (hd : ∀actor,actor<ctas → actor∈(kernelRun
      (Gilbreath.GpuSieveExecution.bucketPrograms cfg ps base).length ctas actions
      (freshKernel (fun i=>(Gilbreath.GpuSieveExecution.bucketPrograms cfg ps base)[i]!))).claims.halted) :
    let programs := Gilbreath.GpuSieveExecution.bucketPrograms cfg ps base
    let choices := kernelChoices programs.length ctas actions (freshKernel (fun i=>programs[i]!))
    Interleaves programs (emitRun choices programs).2 := by
  have hh := completed_kernel_interleaving
    (Gilbreath.GpuSieveExecution.bucketPrograms cfg ps base).length ctas actions
    (fun i=>(Gilbreath.GpuSieveExecution.bucketPrograms cfg ps base)[i]!) hc hd
  rw [functionQueues_list] at hh
  exact hh

/-- Full execution-derived pipeline certificate. The first completion condition
is the source CTA-return condition; the second is the completed physical
reservation program, which uses the same indexed-pop semantics for atomic batches. -/
theorem completed_bucket_schedule (cfg : Gilbreath.GpuSieveExecution.Config) (ps : List Nat)
    (base ctas : Nat) (actions : List Action) (reservationChoices : List Nat) (hc : 0<ctas)
    (hd : ∀actor,actor<ctas → actor∈(kernelRun
      (Gilbreath.GpuSieveExecution.bucketPrograms cfg ps base).length ctas actions
      (freshKernel (fun i=>(Gilbreath.GpuSieveExecution.bucketPrograms cfg ps base)[i]!))).claims.halted)
    (hr : let programs := Gilbreath.GpuSieveExecution.bucketPrograms cfg ps base
      let choices := kernelChoices programs.length ctas actions (freshKernel (fun i=>programs[i]!))
      (emitRun reservationChoices ([(emitRun choices programs).2].map (roundBatches cfg.bufferCap))).1.all List.isEmpty=true) :
    let programs := Gilbreath.GpuSieveExecution.bucketPrograms cfg ps base
    let choices := kernelChoices programs.length ctas actions (freshKernel (fun i=>programs[i]!))
    Gilbreath.GpuSieveExecution.ValidSchedule
      (executionConfig cfg ps base [choices] reservationChoices) ps base := by
  apply executionConfig_valid
  · have he := completed_kernel_queues
      (Gilbreath.GpuSieveExecution.bucketPrograms cfg ps base).length ctas actions
      (fun i=>(Gilbreath.GpuSieveExecution.bucketPrograms cfg ps base)[i]!) hc hd
    simp only [emitRounds]
    have hk := kernelChoices_remaining
      (Gilbreath.GpuSieveExecution.bucketPrograms cfg ps base).length ctas actions
      (freshKernel (fun i=>(Gilbreath.GpuSieveExecution.bucketPrograms cfg ps base)[i]!))
    change (emitRun
      (kernelChoices (Gilbreath.GpuSieveExecution.bucketPrograms cfg ps base).length ctas actions
        (freshKernel (fun i=>(Gilbreath.GpuSieveExecution.bucketPrograms cfg ps base)[i]!)))
      (functionQueues (Gilbreath.GpuSieveExecution.bucketPrograms cfg ps base).length
        (fun i=>(Gilbreath.GpuSieveExecution.bucketPrograms cfg ps base)[i]!))).1=_ at hk
    rw [functionQueues_list] at hk
    rw [hk]
    simp only [functionQueues,List.all_map,List.all_eq_true,List.mem_range,Function.comp_apply]
    intro i hi
    rw [he i hi]
    rfl
  · exact hr

theorem popAt_length (i : Nat) (queues : List (List α)) (h : α) (next : List (List α))
    (he : popAt i queues=some (h,next)) : next.length=queues.length := by
  obtain ⟨before,tail,after,hq,hn⟩ := popAt_split i queues h next he
  simp only [hq,hn,List.length_append,List.length_cons]

theorem popAt_preserves_empty (i : Nat) (queues : List (List α)) (h : α) (next : List (List α))
    (he : popAt i queues=some (h,next)) (j : Nat) (hj : queues[j]! = []) : next[j]! = [] := by
  induction i generalizing queues next j with
  | zero =>
    cases queues with
    | nil => contradiction
    | cons q rest =>
      cases q with
      | nil => contradiction
      | cons a tail =>
        simp only [popAt,Option.some.injEq,Prod.mk.injEq] at he
        rcases he with ⟨rfl,rfl⟩
        cases j with
        | zero => simp at hj
        | succ j => exact hj
  | succ i ih =>
    cases queues with
    | nil => contradiction
    | cons q rest =>
      cases hx : popAt i rest with
      | none => simp [popAt,hx] at he
      | some result =>
        rcases result with ⟨a,tail⟩
        simp only [popAt,hx,Option.map_some,Option.some.injEq,Prod.mk.injEq] at he
        rcases he with ⟨rfl,rfl⟩
        cases j with
        | zero => exact hj
        | succ j => exact ih rest tail hx j hj

inductive FlushAction where
  | reserve (round : Nat)
  | finish (round : Nat)
  deriving Repr

structure FlushState (α : Type) where
  pending : List (List α)
  finished : List Nat

def flushStep (action : FlushAction) (s : FlushState α) : FlushState α :=
  match action with
  | .reserve i => match popAt i s.pending with
    | none => s
    | some (_,next) => ⟨next,s.finished⟩
  | .finish i => if i<s.pending.length ∧ s.pending[i]! = [] then ⟨s.pending,s.finished++[i]⟩ else s

def flushRun : List FlushAction → FlushState α → FlushState α
  | [],s => s
  | a::rest,s => flushRun rest (flushStep a s)

def FlushInvariant (s : FlushState α) : Prop := ∀i∈s.finished,s.pending[i]! = []

theorem flushStep_invariant (action : FlushAction) (s : FlushState α) (hs : FlushInvariant s) :
    FlushInvariant (flushStep action s) := by
  cases action with
  | reserve i =>
    simp only [flushStep]
    cases he : popAt i s.pending with
    | none => exact hs
    | some result =>
      rcases result with ⟨h,next⟩
      intro j hj
      exact popAt_preserves_empty i s.pending h next he j (hs j hj)
  | finish i =>
    simp only [flushStep]
    split
    · rename_i hg
      intro j hj
      rcases List.mem_append.mp hj with hj|hj
      · exact hs j hj
      · simp only [List.mem_singleton] at hj; subst j; exact hg.2
    · exact hs

theorem flushStep_length (action : FlushAction) (s : FlushState α) :
    (flushStep action s).pending.length=s.pending.length := by
  cases action with
  | reserve i =>
    simp only [flushStep]
    cases he : popAt i s.pending with
    | none => rfl
    | some result => exact popAt_length i _ result.1 result.2 he
  | finish i => simp only [flushStep]; split <;> rfl

theorem flushRun_invariant (actions : List FlushAction) (s : FlushState α) (hs : FlushInvariant s) :
    FlushInvariant (flushRun actions s) ∧ (flushRun actions s).pending.length=s.pending.length := by
  induction actions generalizing s with
  | nil => exact ⟨hs,rfl⟩
  | cons a rest ih =>
    have hh := ih (flushStep a s) (flushStep_invariant a s hs)
    exact ⟨hh.1,hh.2.trans (flushStep_length a s)⟩

def flushChoices : List FlushAction → List Nat
  | [] => []
  | .reserve i::rest => i::flushChoices rest
  | .finish _::rest => flushChoices rest

theorem flushChoices_remaining (actions : List FlushAction) (s : FlushState α) :
    (emitRun (flushChoices actions) s.pending).1=(flushRun actions s).pending := by
  induction actions generalizing s with
  | nil => rfl
  | cons a rest ih =>
    cases a with
    | reserve i =>
      simp only [flushChoices,flushRun,flushStep,emitRun]
      cases he : popAt i s.pending with
      | none => exact ih s
      | some result => exact ih ⟨result.2,s.finished⟩
    | finish i =>
      simp only [flushChoices,flushRun,flushStep]
      split
      · exact ih ⟨s.pending,s.finished++[i]⟩
      · exact ih s

/-- The per-round post-flush barrier/return guard proves the reservation stage
complete, instead of supplying an Interleaves or empty-output premise. -/
theorem completed_flush_interleaving (actions : List FlushAction) (programs : List (List α))
    (hd : ∀i,i<programs.length → i∈(flushRun actions ⟨programs,[]⟩).finished) :
    Interleaves programs (emitRun (flushChoices actions) programs).2 := by
  have hs := flushRun_invariant actions (FlushState.mk programs []) (by intro i hi; contradiction)
  apply emitRun_complete
  rw [flushChoices_remaining actions (FlushState.mk programs [])]
  apply List.all_eq_true.mpr
  intro queue hq
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hq
  have hip : i<programs.length := by rw [hs.2] at hi; exact hi
  have hh := hs.1 i (hd i hip)
  rw [getElem!_pos _ i hi] at hh
  rw [←he,hh]
  rfl

theorem completed_flush_empty (actions : List FlushAction) (programs : List (List α))
    (hd : ∀i,i<programs.length → i∈(flushRun actions ⟨programs,[]⟩).finished) :
    (emitRun (flushChoices actions) programs).1.all List.isEmpty=true := by
  have hs := flushRun_invariant actions (FlushState.mk programs []) (by intro i hi; contradiction)
  rw [flushChoices_remaining actions (FlushState.mk programs [])]
  apply List.all_eq_true.mpr
  intro queue hq
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hq
  have hip : i<programs.length := by rw [hs.2] at hi; exact hi
  have hh := hs.1 i (hd i hip)
  rw [getElem!_pos _ i hi] at hh
  rw [←he,hh]
  rfl

theorem kernelRun_append (numPrimes ctas : Nat) (a b : List Action) (s : KernelState α) :
    kernelRun numPrimes ctas (a++b) s=kernelRun numPrimes ctas b (kernelRun numPrimes ctas a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,kernelRun,ih]

def kernelRoundChoices (numPrimes ctas : Nat) : List (List Action) → KernelState α → List (List Nat)
  | [],_ => []
  | actions::rest,s => kernelChoices numPrimes ctas actions s ::
      kernelRoundChoices numPrimes ctas rest (kernelRun numPrimes ctas actions s)

theorem kernelRoundChoices_remaining (numPrimes ctas : Nat) (groups : List (List Action)) (s : KernelState α) :
    (emitRounds (kernelRoundChoices numPrimes ctas groups s) (functionQueues numPrimes s.queues)).1=
      functionQueues numPrimes (kernelRun numPrimes ctas groups.flatten s).queues := by
  induction groups generalizing s with
  | nil => rfl
  | cons a rest ih =>
    simp only [kernelRoundChoices,emitRounds,List.flatten_cons,kernelRun_append]
    rw [kernelChoices_remaining]
    exact ih _

/-- Both execution-stage completion guards derive ValidSchedule, rather than
assuming complete interleavings or the desired emitted buffers. -/
theorem completed_grouped_pipeline_schedule
    (cfg : Gilbreath.GpuSieveExecution.Config) (ps : List Nat) (base ctas : Nat)
    (groups : List (List Action)) (flushActions : List FlushAction) (hc : 0<ctas)
    (hd : ∀actor,actor<ctas → actor∈(kernelRun
      (Gilbreath.GpuSieveExecution.bucketPrograms cfg ps base).length ctas groups.flatten
      (freshKernel (fun i=>(Gilbreath.GpuSieveExecution.bucketPrograms cfg ps base)[i]!))).claims.halted)
    (hf : let programs := Gilbreath.GpuSieveExecution.bucketPrograms cfg ps base
      let choices := kernelRoundChoices programs.length ctas groups (freshKernel (fun i=>programs[i]!))
      let batches := (emitRounds choices programs).2.map (roundBatches cfg.bufferCap)
      ∀round,round<batches.length → round∈(flushRun flushActions ⟨batches,[]⟩).finished) :
    let programs := Gilbreath.GpuSieveExecution.bucketPrograms cfg ps base
    let choices := kernelRoundChoices programs.length ctas groups (freshKernel (fun i=>programs[i]!))
    Gilbreath.GpuSieveExecution.ValidSchedule
      (executionConfig cfg ps base choices (flushChoices flushActions)) ps base := by
  apply executionConfig_valid
  · have he := completed_kernel_queues
      (Gilbreath.GpuSieveExecution.bucketPrograms cfg ps base).length ctas groups.flatten
      (fun i=>(Gilbreath.GpuSieveExecution.bucketPrograms cfg ps base)[i]!) hc hd
    have hk := kernelRoundChoices_remaining
      (Gilbreath.GpuSieveExecution.bucketPrograms cfg ps base).length ctas groups
      (freshKernel (fun i=>(Gilbreath.GpuSieveExecution.bucketPrograms cfg ps base)[i]!))
    change (emitRounds
      (kernelRoundChoices (Gilbreath.GpuSieveExecution.bucketPrograms cfg ps base).length ctas groups
        (freshKernel (fun i=>(Gilbreath.GpuSieveExecution.bucketPrograms cfg ps base)[i]!)))
      (functionQueues (Gilbreath.GpuSieveExecution.bucketPrograms cfg ps base).length
        (fun i=>(Gilbreath.GpuSieveExecution.bucketPrograms cfg ps base)[i]!))).1=_ at hk
    rw [functionQueues_list] at hk
    rw [hk]
    simp only [functionQueues,List.all_map,List.all_eq_true,List.mem_range,Function.comp_apply]
    intro i hi
    rw [he i hi]
    rfl
  · exact completed_flush_empty flushActions _ hf

end Gilbreath.WorkDistribution
