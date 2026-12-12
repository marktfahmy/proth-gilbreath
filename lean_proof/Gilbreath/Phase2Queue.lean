import Gilbreath.Phase2Host

set_option maxRecDepth 10000

namespace Gilbreath.Phase2Queue

/-- A reserve and its later store are distinct scheduler events. -/
inductive Thread where
  | pending
  | reserved (slot : Nat)
  | finished (slot : Option Nat)
  deriving DecidableEq, Repr

def slotOf : Thread → Option Nat
  | .pending => none
  | .reserved i => some i
  | .finished i => i

def isFinished : Thread → Bool
  | .finished _ => true
  | _ => false

def update {α : Type} (f : Nat → α) (i : Nat) (value : α) : Nat → α :=
  fun j => if j=i then value else f j

structure State where
  counter : Nat
  memory : Nat → Nat
  threads : Nat → Thread
  /-- Ghost reservation history; the physical memory is proved to realize it. -/
  owners : List Nat

def fresh (stale : Nat → Nat) : State := ⟨0, stale, fun _ => .pending, []⟩

def reserve (s : State) (b : Nat) : State :=
  ⟨s.counter+1, s.memory, update s.threads b (.reserved s.counter), s.owners++[b]⟩

def skip (s : State) (b : Nat) : State :=
  ⟨s.counter, s.memory, update s.threads b (.finished none), s.owners⟩

def store (s : State) (b slot : Nat) : State :=
  ⟨s.counter, update s.memory slot b, update s.threads b (.finished (some slot)), s.owners⟩

/-- One source instruction for actor b. Repeated invocations after completion and
out-of-range threads do nothing. AtomicAdd returns the old counter into reserved. -/
def threadStep (n : Nat) (need : Nat → Bool) (b : Nat) (s : State) : State :=
  if b<n then match s.threads b with
    | .pending => if need b then reserve s b else skip s b
    | .reserved slot => store s b slot
    | .finished _ => s
  else s

def run (n : Nat) (need : Nat → Bool) : List Nat → State → State
  | [], s => s
  | b::rest, s => run n need rest (threadStep n need b s)

structure Invariant (n : Nat) (need : Nat → Bool) (s : State) : Prop where
  count : s.counter = s.owners.length
  nodup : s.owners.Nodup
  selected : ∀ b, b ∈ s.owners → b<n ∧ need b = true
  slots : ∀ b slot, slotOf (s.threads b) = some slot ↔ s.owners[slot]? = some b
  skips : ∀ b, s.threads b = .finished none → b<n ∧ need b = false
  outside : ∀ b, n≤b → s.threads b = .pending
  written : ∀ b slot, s.threads b = .finished (some slot) → s.memory slot = b

theorem fresh_invariant (n : Nat) (need : Nat → Bool) (stale : Nat → Nat) :
    Invariant n need (fresh stale) := by
  refine ⟨rfl, by simp [fresh], ?_, ?_, ?_, ?_, ?_⟩
  · intro b hb; contradiction
  · intro b slot; simp [fresh, slotOf]
  · intro b hb; contradiction
  · intro b _; rfl
  · intro b slot hb; contradiction

theorem pending_not_owner (n : Nat) (need : Nat → Bool) (s : State)
    (h : Invariant n need s) (b : Nat) (hb : s.threads b = .pending) : b ∉ s.owners := by
  intro hm
  obtain ⟨slot, hs⟩ := List.mem_iff_getElem?.mp hm
  have ho := (h.slots b slot).2 hs
  simp only [hb, slotOf] at ho
  contradiction

theorem append_lookup (owners : List Nat) (b slot : Nat) :
    (owners++[b])[slot]? = if slot=owners.length then some b else owners[slot]? := by
  rw [List.getElem?_append]
  by_cases hl : slot<owners.length
  · simp only [hl, show slot≠owners.length by omega, ↓reduceIte]
  · simp only [hl, ↓reduceIte, List.getElem?_singleton]
    have hz : owners[slot]? = none := List.getElem?_eq_none (by omega)
    by_cases he : slot=owners.length
    · subst slot; simp
    · simp only [he, show slot-owners.length≠0 by omega, hz, ↓reduceIte]

theorem reserve_invariant (n : Nat) (need : Nat → Bool) (s : State) (b : Nat)
    (h : Invariant n need s) (hb : b<n) (hn : need b = true) (hp : s.threads b = .pending) :
    Invariant n need (reserve s b) := by
  have hf := pending_not_owner n need s h b hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change s.counter+1 = (s.owners++[b]).length
    simp only [List.length_append, List.length_singleton, h.count]
  · apply List.nodup_append.mpr
    refine ⟨h.nodup, by simp, ?_⟩
    intro a ha c hc he
    have hc' : c=b := by simpa only [List.mem_singleton] using hc
    have hab : a=b := he.trans hc'
    exact hf (hab ▸ ha)
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact h.selected a ha
    · have he : a=b := by simpa only [List.mem_singleton] using ha
      subst a
      exact ⟨hb, hn⟩
  · intro a slot
    change slotOf (update s.threads b (.reserved s.counter) a) = some slot ↔
      (s.owners++[b])[slot]? = some a
    rw [append_lookup]
    by_cases hab : a=b
    · subst a
      simp only [update, ↓reduceIte, slotOf]
      by_cases hs : slot=s.owners.length
      · simp only [hs, h.count, ↓reduceIte]
      · simp only [hs, ↓reduceIte]
        have ho : s.owners[slot]? ≠ some b := by
          intro hh
          exact hf (List.mem_iff_getElem?.mpr ⟨slot, hh⟩)
        simp only [ho, iff_false, Option.some.injEq]
        rw [h.count]
        exact Ne.symm hs
    · simp only [update, hab, ↓reduceIte]
      by_cases hs : slot=s.owners.length
      · rw [h.slots]
        simp [hs, Ne.symm hab]
      · simp only [hs, ↓reduceIte]
        exact h.slots a slot
  · intro a ha
    change update s.threads b (.reserved s.counter) a = .finished none at ha
    by_cases hab : a=b
    · simp only [update, hab, ↓reduceIte] at ha; cases ha
    · simp only [update, hab, ↓reduceIte] at ha
      exact h.skips a ha
  · intro a ha
    change update s.threads b (.reserved s.counter) a = .pending
    have hab : a≠b := by omega
    simp only [update, hab, ↓reduceIte]
    exact h.outside a ha
  · intro a slot ha
    change update s.threads b (.reserved s.counter) a = .finished (some slot) at ha
    by_cases hab : a=b
    · simp only [update, hab, ↓reduceIte] at ha; cases ha
    · simp only [update, hab, ↓reduceIte] at ha
      exact h.written a slot ha

theorem skip_invariant (n : Nat) (need : Nat → Bool) (s : State) (b : Nat)
    (h : Invariant n need s) (hb : b<n) (hn : need b = false) (hp : s.threads b = .pending) :
    Invariant n need (skip s b) := by
  refine ⟨h.count, h.nodup, h.selected, ?_, ?_, ?_, ?_⟩
  · intro a slot
    change slotOf (update s.threads b (.finished none) a) = some slot ↔ s.owners[slot]? = some a
    by_cases hab : a=b
    · subst a
      have hs := h.slots b slot
      simpa only [update, ↓reduceIte, hp, slotOf] using hs
    · simp only [update, hab, ↓reduceIte]
      exact h.slots a slot
  · intro a ha
    change update s.threads b (.finished none) a = .finished none at ha
    by_cases hab : a=b
    · subst a; exact ⟨hb, hn⟩
    · simp only [update, hab, ↓reduceIte] at ha
      exact h.skips a ha
  · intro a ha
    change update s.threads b (.finished none) a = .pending
    have hab : a≠b := by omega
    simp only [update, hab, ↓reduceIte]
    exact h.outside a ha
  · intro a slot ha
    change update s.threads b (.finished none) a = .finished (some slot) at ha
    by_cases hab : a=b
    · simp only [update, hab, ↓reduceIte] at ha; cases ha
    · simp only [update, hab, ↓reduceIte] at ha
      exact h.written a slot ha

theorem store_invariant (n : Nat) (need : Nat → Bool) (s : State) (b slot : Nat)
    (h : Invariant n need s) (hb : b<n) (hp : s.threads b = .reserved slot) :
    Invariant n need (store s b slot) := by
  have howner : s.owners[slot]? = some b := (h.slots b slot).1 (by simp only [hp, slotOf])
  refine ⟨h.count, h.nodup, h.selected, ?_, ?_, ?_, ?_⟩
  · intro a pos
    change slotOf (update s.threads b (.finished (some slot)) a) = some pos ↔ s.owners[pos]? = some a
    by_cases hab : a=b
    · subst a
      simpa only [update, ↓reduceIte, hp, slotOf] using h.slots b pos
    · simp only [update, hab, ↓reduceIte]
      exact h.slots a pos
  · intro a ha
    change update s.threads b (.finished (some slot)) a = .finished none at ha
    by_cases hab : a=b
    · simp only [update, hab, ↓reduceIte] at ha; cases ha
    · simp only [update, hab, ↓reduceIte] at ha
      exact h.skips a ha
  · intro a ha
    change update s.threads b (.finished (some slot)) a = .pending
    have hab : a≠b := by omega
    simp only [update, hab, ↓reduceIte]
    exact h.outside a ha
  · intro a pos ha
    change update s.memory slot b pos = a
    change update s.threads b (.finished (some slot)) a = .finished (some pos) at ha
    by_cases hab : a=b
    · subst a
      simp only [update, ↓reduceIte, Thread.finished.injEq, Option.some.injEq] at ha
      subst pos
      simp only [update, ↓reduceIte]
    · simp only [update, hab, ↓reduceIte] at ha
      have hpos : pos≠slot := by
        intro he
        subst pos
        have hother := (h.slots a slot).1 (by simp only [ha, slotOf])
        have he := Option.some.inj (hother.symm.trans howner)
        exact hab he
      simp only [update, hpos, ↓reduceIte]
      exact h.written a pos ha

theorem threadStep_invariant (n : Nat) (need : Nat → Bool) (b : Nat) (s : State)
    (h : Invariant n need s) : Invariant n need (threadStep n need b s) := by
  unfold threadStep
  split
  · rename_i hb
    cases hp : s.threads b with
    | pending =>
      cases hn : need b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact skip_invariant n need s b h hb hn hp
      · simp only [↓reduceIte]
        exact reserve_invariant n need s b h hb hn hp
    | reserved slot => exact store_invariant n need s b slot h hb hp
    | finished slot => exact h
  · exact h

theorem run_invariant (n : Nat) (need : Nat → Bool) (schedule : List Nat) (s : State)
    (h : Invariant n need s) : Invariant n need (run n need schedule s) := by
  induction schedule generalizing s with
  | nil => exact h
  | cons b rest ih => exact ih _ (threadStep_invariant n need b s h)

def Completed (n : Nat) (s : State) : Prop := ∀ b, b<n → isFinished (s.threads b) = true

theorem terminal_owners_mem (n : Nat) (need : Nat → Bool) (s : State)
    (h : Invariant n need s) (hd : Completed n s) (b : Nat) :
    b ∈ s.owners ↔ b<n ∧ need b = true := by
  constructor
  · exact h.selected b
  · intro hb
    have hf := hd b hb.1
    cases hp : s.threads b with
    | pending => simp only [hp, isFinished] at hf; contradiction
    | reserved slot => simp only [hp, isFinished] at hf; contradiction
    | finished opt =>
      cases opt with
      | none =>
        have hs := h.skips b hp
        rw [hb.2] at hs
        exact False.elim (Bool.noConfusion hs.2)
      | some slot =>
        apply List.mem_iff_getElem?.mpr
        refine ⟨slot, (h.slots b slot).1 ?_⟩
        simp only [hp, slotOf]

theorem terminal_owners_permutation (n : Nat) (need : Nat → Bool) (s : State)
    (h : Invariant n need s) (hd : Completed n s) : s.owners.Perm ((List.range n).filter need) := by
  apply (List.perm_ext_iff_of_nodup h.nodup (List.Pairwise.filter need List.nodup_range)).2
  intro b
  rw [terminal_owners_mem n need s h hd b]
  simp only [List.mem_filter, List.mem_range]

theorem finished_with_slot (thread : Thread) (slot : Nat)
    (hs : slotOf thread = some slot) (hf : isFinished thread = true) :
    thread = .finished (some slot) := by
  cases thread with
  | pending => simp only [slotOf] at hs; contradiction
  | reserved pos => simp only [isFinished] at hf; contradiction
  | finished opt =>
    cases opt with
    | none => simp only [slotOf] at hs; contradiction
    | some pos =>
      simp only [slotOf, Option.some.injEq] at hs
      subst pos
      rfl

theorem terminal_physical_slot (n : Nat) (need : Nat → Bool) (s : State)
    (h : Invariant n need s) (hd : Completed n s) (slot : Nat) (hs : slot<s.counter) :
    s.memory slot = s.owners[slot]! := by
  have hl : slot<s.owners.length := by rw [← h.count]; exact hs
  let b := s.owners[slot]'hl
  have ho : s.owners[slot]? = some b := List.getElem?_eq_getElem hl
  have hm : b ∈ s.owners := List.mem_iff_getElem?.mpr ⟨slot, ho⟩
  have hb := h.selected b hm
  have hp := finished_with_slot (s.threads b) slot ((h.slots b slot).2 ho) (hd b hb.1)
  rw [h.written b slot hp]
  exact (List.getElem!_of_getElem? ho).symm

/-- Host-visible queue entries are the physical slots0..counter-1. -/
def output (s : State) : List Nat := List.ofFn (fun i : Fin s.counter => s.memory i.val)

theorem terminal_output_eq_owners (n : Nat) (need : Nat → Bool) (s : State)
    (h : Invariant n need s) (hd : Completed n s) : output s = s.owners := by
  apply List.ext_getElem
  · simp only [output, List.length_ofFn, h.count]
  · intro i hi hj
    have hb : i<s.counter := by simpa only [output, List.length_ofFn] using hi
    simp only [output, List.getElem_ofFn]
    rw [terminal_physical_slot n need s h hd i hb]
    exact getElem!_pos s.owners i hj

theorem completed_output_permutation (n : Nat) (need : Nat → Bool) (schedule : List Nat)
    (stale : Nat → Nat) (hd : Completed n (run n need schedule (fresh stale))) :
    (output (run n need schedule (fresh stale))).Perm ((List.range n).filter need) := by
  have h := run_invariant n need schedule (fresh stale) (fresh_invariant n need stale)
  rw [terminal_output_eq_owners n need _ h hd]
  exact terminal_owners_permutation n need _ h hd

theorem completed_counter_eq (n : Nat) (need : Nat → Bool) (schedule : List Nat)
    (stale : Nat → Nat) (hd : Completed n (run n need schedule (fresh stale))) :
    (run n need schedule (fresh stale)).counter = ((List.range n).filter need).length := by
  have h := run_invariant n need schedule (fresh stale) (fresh_invariant n need stale)
  rw [h.count]
  exact (terminal_owners_permutation n need _ h hd).length_eq

theorem counter_bound (n : Nat) (need : Nat → Bool) (s : State) (h : Invariant n need s) :
    s.counter ≤ n := by
  have hs : s.owners ⊆ List.range n := by
    intro b hb
    exact List.mem_range.mpr (h.selected b hb).1
  have hl := h.nodup.length_le_of_subset hs
  simp only [List.length_range] at hl
  rw [h.count]
  exact hl

theorem reservation_slot_bound (n : Nat) (need : Nat → Bool) (s : State) (b : Nat)
    (h : Invariant n need s) (hb : b<n) (hn : need b=true) (hp : s.threads b = .pending) :
    s.counter<n := by
  have hr := counter_bound n need (reserve s b) (reserve_invariant n need s b h hb hn hp)
  change s.counter+1≤n at hr
  omega

theorem reserved_slot_bound (n : Nat) (need : Nat → Bool) (s : State) (b slot : Nat)
    (h : Invariant n need s) (hp : s.threads b = .reserved slot) : slot<n := by
  have ho := (h.slots b slot).1 (by simp only [hp, slotOf])
  have hl : slot<s.owners.length := (List.getElem?_eq_some_iff.mp ho).1
  have hc := counter_bound n need s h
  rw [← h.count] at hl
  omega

open Gilbreath.Phase2Host

def sourceNeed (input : Nat → Nat) (total effS0 : Nat) : Nat → Bool :=
  Gilbreath.Phase2Execution.queueNeed (screenFlags input total effS0) (totalBlocks total)

def executeQueue (input : Nat → Nat) (total core : Nat) (hasHalo : Bool) (effS0 : Nat)
    (schedule : List Nat) (stale : Nat → Nat) : State :=
  run (coreBlocks total core hasHalo) (sourceNeed input total effS0) schedule (fresh stale)

def executeOrder (input : Nat → Nat) (total core : Nat) (hasHalo : Bool) (effS0 : Nat)
    (schedule : List Nat) (stale : Nat → Nat) : List Nat :=
  output (executeQueue input total core hasHalo effS0 schedule stale)

/-- The needed hp for runPhase2 is DERIVED from source thread completion,
including all delayed physical stores. No permutation/equality certificate is assumed. -/
theorem completed_queue_permutation (input : Nat → Nat) (total core : Nat) (hasHalo : Bool)
    (effS0 : Nat) (schedule : List Nat) (stale : Nat → Nat)
    (hd : Completed (coreBlocks total core hasHalo)
      (executeQueue input total core hasHalo effS0 schedule stale)) :
    (executeOrder input total core hasHalo effS0 schedule stale).Perm
      (queue input total core hasHalo effS0) :=
  completed_output_permutation (coreBlocks total core hasHalo) (sourceNeed input total effS0) schedule stale hd

theorem completed_queue_counter (input : Nat → Nat) (total core : Nat) (hasHalo : Bool)
    (effS0 : Nat) (schedule : List Nat) (stale : Nat → Nat)
    (hd : Completed (coreBlocks total core hasHalo)
      (executeQueue input total core hasHalo effS0 schedule stale)) :
    (executeQueue input total core hasHalo effS0 schedule stale).counter =
      (queue input total core hasHalo effS0).length :=
  completed_counter_eq (coreBlocks total core hasHalo) (sourceNeed input total effS0) schedule stale hd

theorem executeQueue_invariant (input : Nat → Nat) (total core : Nat) (hasHalo : Bool)
    (effS0 : Nat) (schedule : List Nat) (stale : Nat → Nat) :
    Invariant (coreBlocks total core hasHalo) (sourceNeed input total effS0)
      (executeQueue input total core hasHalo effS0 schedule stale) :=
  run_invariant _ _ _ _ (fresh_invariant _ _ _)

theorem completed_queue_physical_slot (input : Nat → Nat) (total core : Nat) (hasHalo : Bool)
    (effS0 : Nat) (schedule : List Nat) (stale : Nat → Nat)
    (hd : Completed (coreBlocks total core hasHalo)
      (executeQueue input total core hasHalo effS0 schedule stale))
    (slot : Nat) (hs : slot < (executeQueue input total core hasHalo effS0 schedule stale).counter) :
    (executeQueue input total core hasHalo effS0 schedule stale).memory slot =
      (executeOrder input total core hasHalo effS0 schedule stale)[slot]! := by
  have h := executeQueue_invariant input total core hasHalo effS0 schedule stale
  unfold executeOrder
  rw [terminal_output_eq_owners _ _ _ h hd]
  exact terminal_physical_slot _ _ _ h hd slot hs

/-- AtomicAdd1's physical32-bit old/new words. -/
def atomicAddOne (old : BitVec 32) : BitVec 32 × BitVec 32 := (old, old+1#32)

theorem atomicAddOne_exact (old : Nat) (h : old+1 < 2^32) :
    (atomicAddOne (BitVec.ofNat 32 old)).1.toNat = old ∧
      (atomicAddOne (BitVec.ofNat 32 old)).2.toNat = old+1 := by
  simp only [atomicAddOne, BitVec.toNat_add, BitVec.toNat_ofNat]
  change old%2^32 = old ∧ (old%2^32+1)%2^32 = old+1
  omega

theorem execute_counter_bound (input : Nat → Nat) (total core : Nat) (hasHalo : Bool)
    (effS0 : Nat) (schedule : List Nat) (stale : Nat → Nat) :
    (executeQueue input total core hasHalo effS0 schedule stale).counter ≤ coreBlocks total core hasHalo :=
  counter_bound _ _ _ (executeQueue_invariant input total core hasHalo effS0 schedule stale)

theorem execute_counter_u32 (input : Nat → Nat) (total core : Nat) (hasHalo : Bool)
    (effS0 : Nat) (schedule : List Nat) (stale : Nat → Nat)
    (ht : total ≤ 2^32) (hc : core ≤ total) :
    (executeQueue input total core hasHalo effS0 schedule stale).counter+1 < 2^32 := by
  have hbound := execute_counter_bound input total core hasHalo effS0 schedule stale
  have hgeom := (host_geometry_no_wrap input total core hasHalo effS0 ht hc).2.1
  omega

theorem execute_reservation_safe (input : Nat → Nat) (total core : Nat) (hasHalo : Bool)
    (effS0 : Nat) (schedule : List Nat) (stale : Nat → Nat) (b : Nat)
    (ht : total ≤ 2^32) (hc : core ≤ total)
    (hb : b < coreBlocks total core hasHalo) (hn : sourceNeed input total effS0 b = true)
    (hp : (executeQueue input total core hasHalo effS0 schedule stale).threads b = .pending) :
    (executeQueue input total core hasHalo effS0 schedule stale).counter < coreBlocks total core hasHalo ∧
      (atomicAddOne (BitVec.ofNat 32 (executeQueue input total core hasHalo effS0 schedule stale).counter)).1.toNat =
        (executeQueue input total core hasHalo effS0 schedule stale).counter ∧
      (atomicAddOne (BitVec.ofNat 32 (executeQueue input total core hasHalo effS0 schedule stale).counter)).2.toNat =
        (executeQueue input total core hasHalo effS0 schedule stale).counter+1 := by
  have hi := executeQueue_invariant input total core hasHalo effS0 schedule stale
  exact ⟨reservation_slot_bound _ _ _ b hi hb hn hp,
    atomicAddOne_exact _ (execute_counter_u32 input total core hasHalo effS0 schedule stale ht hc)⟩

/-- Unique source queue-thread decomposition, including a partial final CTA. -/
theorem queue_launch_coverage (n b : Nat) (hb : b<n) :
    b/256 < (n+255)/256 ∧ b%256 < 256 ∧ (b/256)*256+b%256 = b := by omega

theorem queue_thread_unique (block₁ block₂ lane₁ lane₂ : Nat)
    (h₁ : lane₁<256) (h₂ : lane₂<256) (he : block₁*256+lane₁ = block₂*256+lane₂) :
    block₁=block₂ ∧ lane₁=lane₂ := by omega

/-- Every Pass2A block belongs to exactly its CTA/warp/half; all32 lanes execute
that common warp, with source128-thread CTAs and8 output blocks per CTA. -/
theorem screen_launch_coverage (numBlocks b : Nat) (hb : b<numBlocks) :
    b/8 < (numBlocks+7)/8 ∧ (b%8)/2 < 4 ∧ b%2 < 2 ∧
      2*(4*(b/8)+(b%8)/2)+b%2 = b ∧
      ∀ lane, lane<32 → ((b/8)*128+((b%8)/2)*32+lane)/32 = 4*(b/8)+(b%8)/2 := by
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  intro lane hl
  omega

theorem screen_extra_warps_return (numBlocks warp : Nat) (hw : (numBlocks+1)/2 ≤ warp) :
    numBlocks ≤ 2*warp := by omega

end Gilbreath.Phase2Queue
