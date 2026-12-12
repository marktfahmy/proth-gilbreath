import Gilbreath.SieveExecution

namespace Gilbreath.Phase1.Buckets

/-- Global atomic reservation state. `written[i]` is the record at global slot i.
A failed capacity check advances the counter and raises the sticky overflow flag. -/
structure Global (α : Type) where
  counter : Nat
  written : List α
  overflow : Bool
  deriving Repr

def reserve (cap : Nat) (records : List α) (s : Global α) : Global α :=
  ⟨s.counter+records.length,s.written++records.take (cap-s.counter),
    s.overflow || decide (cap<s.counter+records.length)⟩

def spill (cap : Nat) : List α → Global α → Global α
  | [], s => s
  | h::t, s => spill cap t (reserve cap [h] s)

theorem reserve_counter (cap : Nat) (records : List α) (s : Global α) :
    (reserve cap records s).counter=s.counter+records.length := rfl

theorem reserve_flag (cap : Nat) (records : List α) (s : Global α)
    (h : (reserve cap records s).overflow=false) :
    s.overflow=false ∧ s.counter+records.length≤cap := by
  simp only [reserve,Bool.or_eq_false_iff,decide_eq_false_iff_not] at h
  exact ⟨h.1,by omega⟩

theorem reserve_exact (cap : Nat) (records : List α) (s : Global α)
    (h : (reserve cap records s).overflow=false) :
    (reserve cap records s).written=s.written++records := by
  have hc := (reserve_flag cap records s h).2
  have htake : records.take (cap-s.counter)=records := List.take_of_length_le (by omega)
  simp only [reserve,htake]

theorem reserve_slots (cap : Nat) (records : List α) (s : Global α)
    (hs : s.counter=s.written.length) (h : (reserve cap records s).overflow=false) :
    (reserve cap records s).counter=(reserve cap records s).written.length := by
  rw [reserve_counter,reserve_exact cap records s h,List.length_append,hs]

theorem reserve_natural_nonwrap (cap : Nat) (records : List α) (s : Global α)
    (h : s.counter+records.length<2^32) :
    ((BitVec.ofNat 32 s.counter)+(BitVec.ofNat 32 records.length)).toNat=s.counter+records.length := by
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem spill_counter (cap : Nat) (records : List α) (s : Global α) :
    (spill cap records s).counter=s.counter+records.length := by
  induction records generalizing s with
  | nil => simp [spill]
  | cons h t ih => simp [spill,ih,reserve,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem spill_flag (cap : Nat) (records : List α) (s : Global α)
    (h : (spill cap records s).overflow=false) : s.overflow=false := by
  induction records generalizing s with
  | nil => exact h
  | cons a t ih =>
    exact (reserve_flag cap [a] s (ih _ h)).1

theorem spill_exact (cap : Nat) (records : List α) (s : Global α)
    (h : (spill cap records s).overflow=false) :
    (spill cap records s).written=s.written++records := by
  induction records generalizing s with
  | nil => simp [spill]
  | cons a t ih =>
    have hr := spill_flag cap t (reserve cap [a] s) h
    rw [spill,ih _ h,reserve_exact cap [a] s hr]
    simp [List.append_assoc]

/-- One completed write-combining round: the first BUF_CAP reservations stay
in shared memory; excess records take the direct global fallback; then the
clamped shared prefix is flushed under a single contiguous global reservation. -/
def bufferedRound (bufCap globalCap : Nat) (records : List α) (s : Global α) : Global α :=
  reserve globalCap (records.take bufCap) (spill globalCap (records.drop bufCap) s)

theorem bufferedRound_counter (bufCap globalCap : Nat) (records : List α) (s : Global α) :
    (bufferedRound bufCap globalCap records s).counter=s.counter+records.length := by
  simp only [bufferedRound,reserve_counter,spill_counter,List.length_take,List.length_drop]
  omega

theorem bufferedRound_exact (bufCap globalCap : Nat) (records : List α) (s : Global α)
    (h : (bufferedRound bufCap globalCap records s).overflow=false) :
    (bufferedRound bufCap globalCap records s).written=
      s.written++records.drop bufCap++records.take bufCap := by
  have hspill := (reserve_flag globalCap (records.take bufCap) (spill globalCap (records.drop bufCap) s) h).1
  rw [bufferedRound,reserve_exact _ _ _ h,spill_exact _ _ _ hspill]

theorem bufferedRound_conserves (bufCap globalCap : Nat) (records : List α) (s : Global α)
    (h : (bufferedRound bufCap globalCap records s).overflow=false) :
    (bufferedRound bufCap globalCap records s).written.Perm (s.written++records) := by
  rw [bufferedRound_exact _ _ _ _ h]
  have hp : (records.drop bufCap++records.take bufCap).Perm (records.take bufCap++records.drop bufCap) := List.perm_append_comm
  have hp' := hp.append_left s.written
  simpa [List.append_assoc,List.take_append_drop] using hp'

/-- Thread-serialized order of shared atomic reservations within a round. -/
structure Shared (α : Type) where
  count : Nat
  pending : List α
  global : Global α

def push (bufCap globalCap : Nat) (h : α) (s : Shared α) : Shared α :=
  if s.count<bufCap then ⟨s.count+1,s.pending++[h],s.global⟩
  else ⟨s.count+1,s.pending,reserve globalCap [h] s.global⟩

def pushes (bufCap globalCap : Nat) : List α → Shared α → Shared α
  | [], s => s
  | h::t, s => pushes bufCap globalCap t (push bufCap globalCap h s)

theorem pushes_shape (bufCap globalCap : Nat) (records : List α) (s : Shared α) :
    (pushes bufCap globalCap records s).count=s.count+records.length ∧
    (pushes bufCap globalCap records s).pending=s.pending++records.take (bufCap-s.count) ∧
    (pushes bufCap globalCap records s).global=spill globalCap (records.drop (bufCap-s.count)) s.global := by
  induction records generalizing s with
  | nil => simp [pushes,spill]
  | cons h t ih =>
    rw [pushes]
    have hh := ih (push bufCap globalCap h s)
    by_cases hs : s.count<bufCap
    · have hr : bufCap-s.count=(bufCap-(s.count+1))+1 := by omega
      simp only [push,hs,ite_true] at hh ⊢
      rw [hr,List.take_succ_cons,List.drop_succ_cons]
      rcases hh with ⟨hc,hp,hg⟩
      refine ⟨by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hc,?_,hg⟩
      simpa [List.append_assoc] using hp
    · have hr : bufCap-s.count=0 := by omega
      have hr' : bufCap-(s.count+1)=0 := by omega
      simpa [push,hs,hr,hr',spill,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh

/-- Actual push decisions followed by the source clamp-and-flush stage. -/
def sourceRound (bufCap globalCap : Nat) (records : List α) (s : Global α) : Global α :=
  let shared := pushes bufCap globalCap records ⟨0,[],s⟩
  reserve globalCap shared.pending shared.global

theorem sourceRound_eq_bufferedRound (bufCap globalCap : Nat) (records : List α) (s : Global α) :
    sourceRound bufCap globalCap records s=bufferedRound bufCap globalCap records s := by
  have hh := pushes_shape bufCap globalCap records (Shared.mk 0 [] s)
  have hp : (pushes bufCap globalCap records ⟨0,[],s⟩).pending=records.take bufCap := by simpa using hh.2.1
  have hg : (pushes bufCap globalCap records ⟨0,[],s⟩).global=spill globalCap (records.drop bufCap) s := by simpa using hh.2.2
  dsimp only [sourceRound]
  rw [hp,hg]
  rfl

theorem sourceRound_conserves (bufCap globalCap : Nat) (records : List α) (s : Global α)
    (h : (sourceRound bufCap globalCap records s).overflow=false) :
    (sourceRound bufCap globalCap records s).written.Perm (s.written++records) := by
  rw [sourceRound_eq_bufferedRound] at h ⊢
  exact bufferedRound_conserves _ _ _ _ h

theorem reservation_ranges_disjoint (old a b i j : Nat) (hi : i<a) (hj : j<b) :
    old+i<old+a+j := by omega

theorem sourceRound_slots (bufCap globalCap : Nat) (records : List α) (s : Global α)
    (hs : s.counter=s.written.length) (h : (sourceRound bufCap globalCap records s).overflow=false) :
    (sourceRound bufCap globalCap records s).counter=(sourceRound bufCap globalCap records s).written.length := by
  have hp := sourceRound_conserves bufCap globalCap records s h
  have hl := hp.length_eq
  rw [sourceRound_eq_bufferedRound,bufferedRound_counter]
  rw [List.length_append,←hs] at hl
  simpa only [sourceRound_eq_bufferedRound] using hl.symm

open Gilbreath.Wheel

theorem scalarTrace_length_le_fuel (pq pc finish fuel : Nat) (s : State) :
    (scalarTrace pq pc finish fuel s).length≤fuel := by
  induction fuel generalizing s with
  | zero => simp [scalarTrace]
  | succ fuel ih =>
    simp only [scalarTrace]
    split
    · simp only [List.length_cons]
      have hh := ih (scalarStep pq pc s)
      omega
    · simp

theorem scalarTrace_length_of_stop (pq : Nat) (pc : Fin 8) (finish fuel start n : Nat)
    (hn : finish≤(stateAt (30*pq+residue pc.val) (start+n)).byte) :
    (scalarTrace pq pc.val finish fuel (stateAt (30*pq+residue pc.val) start)).length≤n := by
  by_cases hf : fuel≤n
  · exact Nat.le_trans (scalarTrace_length_le_fuel _ _ _ _ _) hf
  · rw [show fuel=n+(fuel-n) by omega,scalarTrace_split]
    rw [scalarTrace_stopped pq pc finish (fuel-n) (start+n) hn,List.append_nil]
    exact scalarTrace_length_le_fuel _ _ _ _ _

theorem scalarTrace_period_length (pq : Nat) (pc : Fin 8) (finish fuel start width : Nat)
    (hp : 0<30*pq+residue pc.val)
    (hw : finish≤(stateAt (30*pq+residue pc.val) start).byte+width) :
    (scalarTrace pq pc.val finish fuel (stateAt (30*pq+residue pc.val) start)).length≤
      8*(width/(30*pq+residue pc.val)+1) := by
  apply scalarTrace_length_of_stop
  rw [← jumpPeriods_stateAt]
  change finish≤(stateAt (30*pq+residue pc.val) start).byte+
    (width/(30*pq+residue pc.val)+1)*(30*pq+residue pc.val)
  have hr := Nat.mod_lt width hp
  have he := Nat.mod_add_div width (30*pq+residue pc.val)
  rw [Nat.mul_comm (30*pq+residue pc.val)] at he
  simp only [Nat.add_mul,Nat.one_mul]
  omega

theorem intervalTrace_length (pq : Nat) (pc : Fin 8) (lo hi : Nat)
    (hp : 71≤30*pq+residue pc.val) (hpmax : 30*pq+residue pc.val≤1000004096)
    (hlo : 30*lo≤1000000020000000000) (hlh : lo≤hi) :
    (intervalTrace pq pc.val lo hi).length≤8*((hi-lo)/(30*pq+residue pc.val)+1) := by
  let p := 30*pq+residue pc.val
  have hp0 : 0<p := by dsimp [p];omega
  have hprod := (init_product_lower p (30*lo) hp0).1
  have hbyte : lo≤(stateAt p (startRank p (30*lo))).byte := by
    change lo≤p*multiplier (startRank p (30*lo))/30
    rw [multiplier_startRank]
    omega
  unfold intervalTrace
  rw [initialState_eq_stateAt p (30*lo) hp hpmax hlo]
  have hw : hi≤(stateAt p (startRank p (30*lo))).byte+(hi-lo) := by omega
  exact scalarTrace_period_length pq pc hi (8*hi) (startRank p (30*lo)) (hi-lo) hp0 hw

theorem map_nodup_on (f : α → β) (xs : List α) (hn : xs.Nodup)
    (hi : ∀ a∈xs, ∀ b∈xs, f a=f b → a=b) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rcases List.nodup_cons.mp hn with ⟨hnot,htail⟩
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      rcases List.mem_map.mp hm with ⟨b,hb,he⟩
      have hab := hi a (by simp) b (by simp [hb]) he.symm
      exact hnot (hab ▸ hb)
    · exact ih htail (fun a ha b hb he => hi a (by simp [ha]) b (by simp [hb]) he)

/-- Every distinct wheel-eligible integer has a distinct rank below the explicit bound. -/
theorem wheel_list_length (ps : List Nat) (P : Nat) (hn : ps.Nodup)
    (hp : ∀ p∈ps, p≤P ∧ toBit (p%30)<8) : ps.length≤8*(P/30+1) := by
  have hrank : (ps.map rank).Nodup := map_nodup_on rank ps hn (by
    intro a ha b hb he
    have hh := congrArg multiplier he
    rw [multiplier_rank a (hp a ha).2,multiplier_rank b (hp b hb).2] at hh
    exact hh)
  have hs : ps.map rank ⊆ List.range (8*(P/30+1)) := by
    intro r hr
    rcases List.mem_map.mp hr with ⟨p,hp',he⟩
    have hq := Nat.div_le_div_right (c:=30) (hp p hp').1
    have hb := (hp p hp').2
    apply List.mem_range.mpr
    rw [←he]
    unfold rank
    omega
  have hh := hrank.length_le_of_subset hs
  simpa only [List.length_map,List.length_range] using hh

theorem count_below (ps : List Nat) (hn : ps.Nodup) (B : Nat) :
    (ps.filter (fun p => p≤B)).length≤B+1 := by
  have hf : (ps.filter (fun p => p≤B)).Nodup := List.Pairwise.filter _ hn
  have hs : ps.filter (fun p => p≤B) ⊆ List.range (B+1) := by
    intro p hp
    have hh := (List.mem_filter.mp hp).2
    have hle : p≤B := of_decide_eq_true hh
    simp;omega
  simpa only [List.length_range] using hf.length_le_of_subset hs

def belowWeight (B weight p : Nat) : Nat := if p≤B/weight then weight else 0

theorem sum_belowWeight (ps : List Nat) (B weight : Nat) :
    (ps.map (belowWeight B weight)).sum=weight*(ps.filter (fun p => p≤B/weight)).length := by
  induction ps with
  | nil => simp [belowWeight]
  | cons p ps ih =>
    by_cases hp : p≤B/weight <;> simp [belowWeight,hp,ih,Nat.mul_add,Nat.add_comm]

theorem sum_belowWeight_bound (ps : List Nat) (hn : ps.Nodup) (B weight : Nat) :
    (ps.map (belowWeight B weight)).sum≤B+weight := by
  rw [sum_belowWeight]
  have hc := Nat.mul_le_mul_left weight (count_below ps hn (B/weight))
  have hq := Nat.div_mul_le_self B weight
  rw [Nat.mul_add,Nat.mul_one] at hc
  have he : weight*(B/weight)=(B/weight)*weight := Nat.mul_comm _ _
  omega

theorem floor_five_weights (B p : Nat) (hp : 500001≤p) (hB : B≤8388608) :
    B/p≤belowWeight B 1 p+belowWeight B 2 p+belowWeight B 4 p+
      belowWeight B 8 p+belowWeight B 16 p := by
  have hp0 : 0<p := by omega
  have hq : B/p<17 := (Nat.div_lt_iff_lt_mul hp0).mpr (by omega)
  have hh : ∀ q : Fin 17, q.val≤
      (if 1≤q.val then 1 else 0)+(if 2≤q.val then 2 else 0)+
      (if 4≤q.val then 4 else 0)+(if 8≤q.val then 8 else 0)+(if 16≤q.val then 16 else 0) := by decide
  have h := hh ⟨B/p,hq⟩
  have h1 : 1≤B/p ↔ p≤B/1 := by rw [Nat.le_div_iff_mul_le hp0];simp
  have h2 : 2≤B/p ↔ p≤B/2 := by
    rw [Nat.le_div_iff_mul_le hp0,Nat.le_div_iff_mul_le (by decide : 0<2)];omega
  have h4 : 4≤B/p ↔ p≤B/4 := by
    rw [Nat.le_div_iff_mul_le hp0,Nat.le_div_iff_mul_le (by decide : 0<4)];omega
  have h8 : 8≤B/p ↔ p≤B/8 := by
    rw [Nat.le_div_iff_mul_le hp0,Nat.le_div_iff_mul_le (by decide : 0<8)];omega
  have h16 : 16≤B/p ↔ p≤B/16 := by
    rw [Nat.le_div_iff_mul_le hp0,Nat.le_div_iff_mul_le (by decide : 0<16)];omega
  change B/p≤(if 1≤B/p then 1 else 0)+(if 2≤B/p then 2 else 0)+
    (if 4≤B/p then 4 else 0)+(if 8≤B/p then 8 else 0)+(if 16≤B/p then 16 else 0) at h
  simpa only [h1,h2,h4,h8,h16,belowWeight] using h

theorem sum_map_add (ps : List α) (f g : α → Nat) :
    (ps.map (fun p => f p+g p)).sum=(ps.map f).sum+(ps.map g).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih => simp [ih];omega

theorem sum_map_le (ps : List α) (f g : α → Nat) (h : ∀ p∈ps, f p≤g p) :
    (ps.map f).sum≤(ps.map g).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hhead := h p (by simp)
    have htail := ih (fun q hq => h q (by simp [hq]))
    simp only [List.map_cons,List.sum_cons]
    omega

theorem floor_sum_production (ps : List Nat) (hn : ps.Nodup) (B : Nat)
    (hp : ∀p∈ps, 500001≤p) (hB : B≤8388608) :
    (ps.map (fun p => B/p)).sum≤5*B+31 := by
  have hh := sum_map_le ps (fun p => B/p)
    (fun p => belowWeight B 1 p+belowWeight B 2 p+belowWeight B 4 p+belowWeight B 8 p+belowWeight B 16 p)
    (fun p hm => floor_five_weights B p (hp p hm) hB)
  simp only [sum_map_add] at hh
  have h1 := sum_belowWeight_bound ps hn B 1
  have h2 := sum_belowWeight_bound ps hn B 2
  have h4 := sum_belowWeight_bound ps hn B 4
  have h8 := sum_belowWeight_bound ps hn B 8
  have h16 := sum_belowWeight_bound ps hn B 16
  omega

theorem sum_map_period_bound (ps : List Nat) (B : Nat) :
    (ps.map (fun p => 8*(B/p+1))).sum=8*((ps.map (fun p => B/p)).sum+ps.length) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,ih]
    omega

/-- Conservative bound using every distinct wheel-eligible integer up to the
base-prime maximum; no unproved numerical prime-count fact is used. -/
theorem coarse_counter_bound (ps : List Nat) (B : Nat) (hn : ps.Nodup)
    (hp : ∀p∈ps, 500001≤p ∧ p≤1000004096 ∧ toBit (p%30)<8)
    (hB : B≤8388608) :
    (ps.map (fun p => 8*(B/p+1))).sum≤2468886648 := by
  rw [sum_map_period_bound]
  have hN := wheel_list_length ps 1000004096 hn (fun p hm => (hp p hm).2)
  have hF := floor_sum_production ps hn B (fun p hm => (hp p hm).1) hB
  omega

theorem segment_counter_bound (ps : List Nat) (B : Nat) (hn : ps.Nodup)
    (hp : ∀p∈ps, 98305≤p ∧ p≤1000004096 ∧ toBit (p%30)<8)
    (hB : B≤65536) :
    (ps.map (fun p => 8*(B/p+1))).sum≤2133342080 := by
  rw [sum_map_period_bound]
  have hN := wheel_list_length ps 1000004096 hn (fun p hm => (hp p hm).2)
  have hzero : (ps.map (fun p => B/p)).sum=0 := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      have hhead := (hp p (by simp)).1
      have hz : B/p=0 := Nat.div_eq_of_lt (by omega)
      have htail := ih (List.nodup_cons.mp hn).2 (fun q hq => hp q (by simp [hq])) (by simpa using Nat.le_trans (show ps.length≤(p::ps).length by simp) hN)
      simp [hz,htail]
  omega

theorem production_counter_u32 (n : Nat) (hn : n≤2468886648) : n<2^32 := by omega

theorem coarse_capacity_growth_nonwrap (cap : Nat) (hc : cap<2468886648) :
    cap*3/2+131072+3<2^32 := by omega

theorem segment_capacity_growth_nonwrap (cap : Nat) (hc : cap<2133342080) :
    cap*3/2+32768+3<2^32 := by omega

/-- Complete interleavings of finite per-thread emitted-hit programs.
Each step consumes exactly one actual thread-head event. -/
inductive Interleaves : List (List α) → List α → Prop
  | done (n : Nat) : Interleaves (List.replicate n []) []
  | step (before after : List (List α)) (h : α) (tail rest : List α)
      (next : Interleaves (before++tail::after) rest) :
      Interleaves (before++(h::tail)::after) (h::rest)

theorem Interleaves.conserves {threads : List (List α)} {events : List α}
    (h : Interleaves threads events) : events.Perm threads.flatten := by
  induction h with
  | done n => simp
  | step before after a tail rest h ih =>
    have hi := ih.cons a
    simp only [List.flatten_append,List.flatten_cons] at hi ⊢
    apply hi.trans
    simpa [List.append_assoc] using (List.perm_middle (a:=a) (l₁:=before.flatten) (l₂:=tail++after.flatten)).symm

/-- Any complete source event interleaving survives a full push/spill/flush round. -/
theorem scheduled_round_conserves (threads : List (List α)) (events : List α)
    (schedule : Interleaves threads events) (bufCap globalCap : Nat) (s : Global α)
    (h : (sourceRound bufCap globalCap events s).overflow=false) :
    (sourceRound bufCap globalCap events s).written.Perm (s.written++threads.flatten) := by
  exact (sourceRound_conserves _ _ _ _ h).trans (schedule.conserves.append_left _)

theorem mem_map_decode_self (trace : List Nat) (h : Nat) :
    decodeHit h∈trace.map decodeHit ↔ h∈trace := by
  constructor
  · intro hm
    rcases List.mem_map.mp hm with ⟨k,hk,he⟩
    have hh := decodeHit_injective he
    simpa only [hh] using hk
  · intro hm
    exact List.mem_map.mpr ⟨h,hm,rfl⟩

def restrictHits (lo hi : Nat) (trace : List Nat) : List Nat :=
  trace.filter (fun h => lo≤h/8 ∧ h/8<hi)

theorem restrict_decoded_bounds (lo hi h : Nat) :
    (lo≤h/8 ∧ h/8<hi) ↔ 30*lo≤decodeHit h ∧ decodeHit h<30*hi := by
  have hl := decodeHit_threshold h lo
  have hh := decodeHit_threshold h hi
  omega

/-- Filtering the source's cyclic super-interval stream into one bucket retains
exactly the local interval stream, with no repeated records. -/
theorem restrict_cyclic_perm (pq : Nat) (pc : Fin 8) (base split finish lo hi : Nat)
    (hp : 71≤30*pq+residue pc.val) (hpmax : 30*pq+residue pc.val≤1000004096)
    (hbase : 30*base≤1000000020000000000) (hsplit : 30*split≤1000000020000000000)
    (hlo : 30*lo≤1000000020000000000) (hbs : base≤split) (hsf : split≤finish)
    (hbl : base≤lo) (hlh : lo≤hi) (hhf : hi≤finish) :
    (restrictHits lo hi (cyclicTrace pq pc.val base split finish)).Perm
      (intervalTrace pq pc.val lo hi) := by
  have hn : (restrictHits lo hi (cyclicTrace pq pc.val base split finish)).Nodup :=
    List.Pairwise.filter _ (cyclicTrace_nodup pq pc base split finish hp hpmax hbase hsplit)
  apply (List.perm_ext_iff_of_nodup hn (intervalTrace_nodup pq pc lo hi hp hpmax hlo)).mpr
  intro h
  have hglobal := cyclicTrace_complete pq pc base split finish (decodeHit h) hp hpmax hbase hsplit hbs hsf
  simp only [mem_map_decode_self] at hglobal
  have hG := intervalTrace_complete pq pc base finish (decodeHit h) hp hpmax hbase
  rw [mem_map_decode_self] at hG
  have hL := intervalTrace_complete pq pc lo hi (decodeHit h) hp hpmax hlo
  rw [mem_map_decode_self] at hL
  simp only [restrictHits,List.mem_filter,decide_eq_true_eq,hglobal,hG,restrict_decoded_bounds,hL]
  constructor
  · rintro ⟨⟨q,hq,hx,hB,hp2,hF⟩,hLo,hHi⟩
    exact ⟨q,hq,hx,hLo,hp2,hHi⟩
  · rintro ⟨q,hq,hx,hLo,hp2,hHi⟩
    exact ⟨⟨q,hq,hx,by omega,hp2,by omega⟩,hLo,hHi⟩

structure PrimeProgram where
  pq : Nat
  pc : Fin 8

def PrimeProgram.value (e : PrimeProgram) : Nat := 30*e.pq+residue e.pc.val

theorem PrimeProgram.eligible (e : PrimeProgram) : toBit (e.value%30)<8 := by
  have hr := (wheel_finite e.pc ⟨0,by decide⟩).1
  have hm : e.value%30=residue e.pc.val := by unfold value;omega
  rw [hm,residue_roundtrip]
  exact e.pc.isLt

/-- Each prime program is restricted into one destination bucket from its actual
cyclic super-interval stream before shared/global reservation. -/
def bucketPrograms (es : List PrimeProgram) (base finish lo hi : Nat)
    (split : PrimeProgram → Nat) : List (List Nat) :=
  es.map (fun e => restrictHits lo hi (cyclicTrace e.pq e.pc.val base (split e) finish))

theorem bucketPrograms_length_bound (es : List PrimeProgram) (base finish lo hi : Nat)
    (split : PrimeProgram → Nat)
    (hp : ∀e∈es, 71≤e.value ∧ e.value≤1000004096)
    (hbase : 30*base≤1000000020000000000) (hlo : 30*lo≤1000000020000000000)
    (hsplit : ∀e∈es, base≤split e ∧ split e≤finish ∧ 30*split e≤1000000020000000000)
    (hbl : base≤lo) (hlh : lo≤hi) (hhf : hi≤finish) :
    (bucketPrograms es base finish lo hi split).flatten.length≤
      ((es.map PrimeProgram.value).map (fun p => 8*((hi-lo)/p+1))).sum := by
  unfold bucketPrograms
  simp only [List.length_flatten,List.map_map]
  apply sum_map_le
  intro e he
  have hperm := restrict_cyclic_perm e.pq e.pc base (split e) finish lo hi
    (hp e he).1 (hp e he).2 hbase (hsplit e he).2.2 hlo (hsplit e he).1
    (hsplit e he).2.1 hbl hlh hhf
  have hlen := hperm.length_eq
  dsimp only [Function.comp_def]
  rw [hlen]
  exact intervalTrace_length e.pq e.pc lo hi (hp e he).1 (hp e he).2 hlo hlh

theorem actual_coarse_bucket_counter (es : List PrimeProgram) (base finish lo hi : Nat)
    (split : PrimeProgram → Nat)
    (hn : (es.map PrimeProgram.value).Nodup)
    (hp : ∀e∈es, 500001≤e.value ∧ e.value≤1000004096)
    (hbase : 30*base≤1000000020000000000) (hlo : 30*lo≤1000000020000000000)
    (hsplit : ∀e∈es, base≤split e ∧ split e≤finish ∧ 30*split e≤1000000020000000000)
    (hbl : base≤lo) (hlh : lo≤hi) (hhf : hi≤finish) (hwidth : hi-lo≤8388608) :
    (bucketPrograms es base finish lo hi split).flatten.length≤2468886648 := by
  have he := bucketPrograms_length_bound es base finish lo hi split
    (fun e hm => ⟨by have hh := (hp e hm).1;omega,(hp e hm).2⟩)
    hbase hlo hsplit hbl hlh hhf
  apply Nat.le_trans he
  apply coarse_counter_bound (es.map PrimeProgram.value) (hi-lo) hn
  · intro p hm
    rcases List.mem_map.mp hm with ⟨e,he,hvalue⟩
    subst p
    exact ⟨(hp e he).1,(hp e he).2,e.eligible⟩
  · exact hwidth

/-- Global reservations from all CTAs, in their atomic linearization order. -/
def reserveBatches (cap : Nat) : List (List α) → Global α → Global α
  | [], s => s
  | batch::rest, s => reserveBatches cap rest (reserve cap batch s)

theorem reserveBatches_flag (cap : Nat) (batches : List (List α)) (s : Global α)
    (h : (reserveBatches cap batches s).overflow=false) : s.overflow=false := by
  induction batches generalizing s with
  | nil => exact h
  | cons batch rest ih =>
    exact (reserve_flag cap batch s (ih _ h)).1

theorem reserveBatches_counter (cap : Nat) (batches : List (List α)) (s : Global α) :
    (reserveBatches cap batches s).counter=s.counter+batches.flatten.length := by
  induction batches generalizing s with
  | nil => simp [reserveBatches]
  | cons batch rest ih =>
    simp [reserveBatches,ih,reserve,List.flatten_cons,List.length_append,Nat.add_assoc]

theorem reserveBatches_exact (cap : Nat) (batches : List (List α)) (s : Global α)
    (h : (reserveBatches cap batches s).overflow=false) :
    (reserveBatches cap batches s).written=s.written++batches.flatten := by
  induction batches generalizing s with
  | nil => simp [reserveBatches]
  | cons batch rest ih =>
    have hr := reserveBatches_flag cap rest (reserve cap batch s) h
    rw [reserveBatches,ih _ h,reserve_exact cap batch s hr]
    simp [List.append_assoc]

theorem reserveBatches_append (cap : Nat) (a b : List (List α)) (s : Global α) :
    reserveBatches cap (a++b) s=reserveBatches cap b (reserveBatches cap a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons batch rest ih => simp only [List.cons_append,reserveBatches,ih]

def roundBatches (bufCap : Nat) (records : List α) : List (List α) :=
  (records.drop bufCap).map (fun h => [h]) ++ [records.take bufCap]

theorem reserveBatches_singletons (cap : Nat) (records : List α) (s : Global α) :
    reserveBatches cap (records.map (fun h => [h])) s=spill cap records s := by
  induction records generalizing s with
  | nil => rfl
  | cons h t ih => simp only [List.map_cons,reserveBatches,spill,ih]

theorem sourceRound_eq_reservation_batches (bufCap cap : Nat) (records : List α) (s : Global α) :
    sourceRound bufCap cap records s=reserveBatches cap (roundBatches bufCap records) s := by
  rw [sourceRound_eq_bufferedRound]
  simp only [roundBatches,reserveBatches_append,reserveBatches_singletons,reserveBatches,bufferedRound]

theorem roundBatches_conserve (bufCap : Nat) (records : List α) :
    (roundBatches bufCap records).flatten.Perm records := by
  have hs : ∀ xs : List α, (xs.map (fun h => [h])).flatten=xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons h t ih => simp only [List.map_cons,List.flatten_cons,List.singleton_append,ih]
  have he : (roundBatches bufCap records).flatten=records.drop bufCap++records.take bufCap := by
    simp only [roundBatches,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,hs]
  rw [he]
  have hp : (records.drop bufCap++records.take bufCap).Perm
      (records.take bufCap++records.drop bufCap) := List.perm_append_comm
  simpa using hp

/-- Full global conservation for arbitrary complete interleavings of the CTA
reservation batches produced by the operational shared-buffer programs. -/
theorem concurrent_reservations_conserve (programs : List (List (List α))) (events : List (List α))
    (schedule : Interleaves programs events) (cap : Nat) (s : Global α)
    (h : (reserveBatches cap events s).overflow=false) :
    (reserveBatches cap events s).written.Perm (s.written++programs.flatten.flatten) := by
  rw [reserveBatches_exact _ _ _ h]
  have hp := schedule.conserves
  exact (hp.flatten).append_left _

theorem actual_segment_bucket_counter (es : List PrimeProgram) (base finish lo hi : Nat)
    (split : PrimeProgram → Nat)
    (hn : (es.map PrimeProgram.value).Nodup)
    (hp : ∀e∈es, 98305≤e.value ∧ e.value≤1000004096)
    (hbase : 30*base≤1000000020000000000) (hlo : 30*lo≤1000000020000000000)
    (hsplit : ∀e∈es, base≤split e ∧ split e≤finish ∧ 30*split e≤1000000020000000000)
    (hbl : base≤lo) (hlh : lo≤hi) (hhf : hi≤finish) (hwidth : hi-lo≤65536) :
    (bucketPrograms es base finish lo hi split).flatten.length≤2133342080 := by
  have he := bucketPrograms_length_bound es base finish lo hi split
    (fun e hm => ⟨by have hh := (hp e hm).1;omega,(hp e hm).2⟩)
    hbase hlo hsplit hbl hlh hhf
  apply Nat.le_trans he
  apply segment_counter_bound (es.map PrimeProgram.value) (hi-lo) hn
  · intro p hm
    rcases List.mem_map.mp hm with ⟨e,he,hvalue⟩
    subst p
    exact ⟨(hp e he).1,(hp e he).2,e.eligible⟩
  · exact hwidth

/-- Executable uint32 atomicAdd counter along global reservation linearization. -/
def counter32 (batches : List (List α)) (seed : BitVec 32) : BitVec 32 :=
  match batches with
  | [] => seed
  | batch::rest => counter32 rest (seed+BitVec.ofNat 32 batch.length)

theorem counter32_exact (batches : List (List α)) (seed : BitVec 32)
    (h : seed.toNat+batches.flatten.length<2^32) :
    (counter32 batches seed).toNat=seed.toNat+batches.flatten.length := by
  induction batches generalizing seed with
  | nil => simp [counter32]
  | cons batch rest ih =>
    have hstep : (seed+BitVec.ofNat 32 batch.length).toNat=seed.toNat+batch.length := by
      simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
      simp only [List.flatten_cons,List.length_append] at h
      omega
    rw [counter32,ih]
    · rw [hstep]
      simp [List.flatten_cons,List.length_append,Nat.add_assoc]
    · rw [hstep]
      simpa [List.flatten_cons,List.length_append,Nat.add_assoc] using h

theorem production_counter32_exact (batches : List (List α))
    (h : batches.flatten.length≤2468886648) :
    (counter32 batches 0).toNat=batches.flatten.length := by
  have hh : (0 : BitVec 32).toNat+batches.flatten.length<2^32 := by
    change 0+batches.flatten.length<2^32
    omega
  have he := counter32_exact batches 0 hh
  change (counter32 batches 0).toNat=0+batches.flatten.length at he
  simpa only [Nat.zero_add] using he

theorem work_counter_bound (numPrimes ctas claims : Nat) (hp : numPrimes≤266667760)
    (hc : ctas≤528) (hclaims : claims≤(numPrimes+255)/256+ctas) : claims*256<2^32 := by omega

/-- Source 256-prime batch/lane arithmetic has one owner for every active index. -/
theorem dynamic_batch_partition (i : Nat) : i=(i/256)*256+i%256 ∧ i%256<256 := by omega

/-- Fine-scatter chunks rounded up to uint4 alignment, for production 8/16 CTAs. -/
def fineChunk (count ctas : Nat) : Nat := (((count+ctas-1)/ctas+3)/4)*4

theorem fineChunk_covers (count ctas : Nat) (hc : ctas=8 ∨ ctas=16) (hp : 0<count) :
    0<fineChunk count ctas ∧ count≤fineChunk count ctas*ctas ∧ fineChunk count ctas%4=0 := by
  rcases hc with hc|hc <;> subst ctas <;> unfold fineChunk <;> omega

theorem fineChunk_unique_owner (count ctas i : Nat) (hc : ctas=8 ∨ ctas=16)
    (hi : i<count) :
    let chunk := fineChunk count ctas
    i/chunk<ctas ∧ (i/chunk)*chunk≤i ∧ i<(i/chunk+1)*chunk ∧
    (∀ q, q*chunk≤i → i<(q+1)*chunk → q=i/chunk) := by
  have hh := fineChunk_covers count ctas hc (by omega)
  let chunk := fineChunk count ctas
  have hp : 0<chunk := hh.1
  have hcnt : count≤chunk*ctas := hh.2.1
  have hq : i/chunk<ctas := (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [Nat.mul_comm] using Nat.lt_of_lt_of_le hi hcnt)
  have hlo : i/chunk*chunk≤i := Nat.div_mul_le_self _ _
  have hhi : i<(i/chunk+1)*chunk := (Nat.div_lt_iff_lt_mul hp).mp (by omega)
  dsimp only
  refine ⟨hq,hlo,hhi,?_⟩
  intro q hlo' hhi'
  exact (Nat.div_eq_of_lt_le hlo' hhi').symm

/-- Exact source coarse record packing: 7-bit fine id, 16-bit byte and 3-bit bit id. -/
def packRecord (fine byte bit : Nat) : Nat := ((fine <<< 19) ||| (byte <<< 3)) ||| bit

theorem packRecord_exact (fine byte bit : Nat) (hb : byte<65536) (hbit : bit<8) :
    packRecord fine byte bit=fine*524288+byte*8+bit := by
  have hlow : byte <<< 3<2^19 := by rw [Nat.shiftLeft_eq];omega
  have hpack := Nat.shiftLeft_add_eq_or_of_lt (i:=19) hlow fine
  have hbitpack := Nat.shiftLeft_add_eq_or_of_lt (i:=3) (show bit<2^3 by omega) byte
  have hlow' : (byte <<< 3)+bit<2^19 := by rw [Nat.shiftLeft_eq];omega
  unfold packRecord
  rw [←hpack]
  have hmid : (fine <<< 19)+(byte <<< 3)=(fine*65536+byte) <<< 3 := by
    simp only [Nat.shiftLeft_eq,Nat.add_mul]
    omega
  rw [hmid,←Nat.shiftLeft_add_eq_or_of_lt (i:=3) (show bit<2^3 by omega)]
  simp only [Nat.shiftLeft_eq,Nat.add_mul]
  omega

theorem unpackRecord_exact (fine byte bit : Nat) (hb : byte<65536) (hbit : bit<8) :
    packRecord fine byte bit/524288=fine ∧
    packRecord fine byte bit%524288=8*byte+bit ∧
    packRecord fine byte bit%524288<524288 := by
  rw [packRecord_exact fine byte bit hb hbit]
  omega

theorem packRecord_u32 (fine byte bit : Nat) (hf : fine<128) (hb : byte<65536) (hbit : bit<8) :
    packRecord fine byte bit<2^32 := by
  rw [packRecord_exact fine byte bit hb hbit]
  omega

/-- The source's vector body and scalar tail partition every input record once. -/
theorem uint4_partition (count i : Nat) (hi : i<count) :
    (i/4<count/4 ∧ i=4*(i/4)+i%4 ∧ i%4<4) ∨
    (4*(count/4)≤i ∧ i<4*(count/4)+4) := by omega

theorem reserveBatches_safe (cap : Nat) (batches : List (List α)) (s : Global α)
    (hs : s.overflow=false) (hc : s.counter+batches.flatten.length≤cap) :
    (reserveBatches cap batches s).overflow=false := by
  induction batches generalizing s with
  | nil => exact hs
  | cons batch rest ih =>
    have hfirst : (reserve cap batch s).overflow=false := by
      simp only [reserve,hs,Bool.false_or,decide_eq_false_iff_not]
      simp only [List.flatten_cons,List.length_append] at hc
      omega
    apply ih _ hfirst
    change s.counter+batch.length+rest.flatten.length≤cap
    simpa only [List.flatten_cons,List.length_append,Nat.add_assoc] using hc

theorem reserveBatches_capacity (cap : Nat) (batches : List (List α)) (s : Global α)
    (hs : s.counter≤cap) (h : (reserveBatches cap batches s).overflow=false) :
    (reserveBatches cap batches s).counter≤cap := by
  induction batches generalizing s with
  | nil => exact hs
  | cons batch rest ih =>
    have hfirst := reserveBatches_flag cap rest (reserve cap batch s) h
    have hcap := (reserve_flag cap batch s hfirst).2
    exact ih _ hcap h

theorem reserveBatches_overflow_iff (cap : Nat) (batches : List (List α)) (s : Global α)
    (hs : s.counter≤cap) (hflag : s.overflow=false) :
    (reserveBatches cap batches s).overflow=false ↔ s.counter+batches.flatten.length≤cap := by
  constructor
  · intro h
    have hh := reserveBatches_capacity cap batches s hs h
    simpa only [reserveBatches_counter] using hh
  · exact reserveBatches_safe cap batches s hflag

def growCap (bump cap : Nat) : Nat := ((cap*3/2+bump+3)/4)*4

theorem growCap_progress (bump cap : Nat) (hb : 1≤bump) : cap<growCap bump cap := by
  unfold growCap
  omega

def retryCapacity (required bump cap : Nat) (hb : 1≤bump) : Nat :=
  if required≤cap then cap else retryCapacity required bump (growCap bump cap) hb
termination_by required-cap
 decreasing_by
  have hh := growCap_progress bump cap hb
  omega

theorem retryCapacity_sufficient (required bump cap : Nat) (hb : 1≤bump) :
    required≤retryCapacity required bump cap hb := by
  rw [retryCapacity]
  split <;> rename_i hc
  · exact hc
  · exact retryCapacity_sufficient required bump (growCap bump cap) hb
termination_by required-cap
 decreasing_by
  have hh := growCap_progress bump cap hb
  omega

theorem coarse_retry_step_nonwrap (required cap : Nat) (hr : required≤2468886648)
    (hc : cap<required) : growCap 131072 cap<2^32 := by
  have hb := coarse_capacity_growth_nonwrap cap (by omega)
  unfold growCap
  omega

theorem segment_retry_step_nonwrap (required cap : Nat) (hr : required≤2133342080)
    (hc : cap<required) : growCap 32768 cap<2^32 := by
  have hb := segment_capacity_growth_nonwrap cap (by omega)
  unfold growCap
  omega

theorem mapped_rounds_conserve (bufCap : Nat) (programs : List (List α)) :
    ((programs.map (roundBatches bufCap)).flatten).flatten.Perm programs.flatten := by
  induction programs with
  | nil => simp
  | cons records rest ih =>
    simp only [List.map_cons,List.flatten_cons,List.flatten_append]
    exact (roundBatches_conserve bufCap records).append ih

/-- Complete two-level execution: each CTA executes shared-buffer push/fallback/
flush, and all its actual reservations enter an arbitrary complete global
atomic order. Overflow-zero conservation is derived from these operations. -/
theorem buffer_pipeline_exact (bufCap cap : Nat) (programs : List (List α))
    (events : List (List α)) (schedule : Interleaves (programs.map (roundBatches bufCap)) events)
    (h : (reserveBatches cap events (Global.mk 0 [] false)).overflow=false) :
    (reserveBatches cap events (Global.mk 0 [] false)).written.Perm programs.flatten := by
  have hc := concurrent_reservations_conserve (programs.map (roundBatches bufCap)) events schedule cap
    (Global.mk 0 [] false) h
  simp only [List.nil_append] at hc
  exact hc.trans (mapped_rounds_conserve bufCap programs)

/-- Preserved bucket records give exactly the same padded atomicOr marks. -/
theorem buffer_pipeline_marking (bufCap cap : Nat) (programs : List (List Nat))
    (events : List (List Nat)) (schedule : Interleaves (programs.map (roundBatches bufCap)) events)
    (h : (reserveBatches cap events (Global.mk 0 [] false)).overflow=false)
    (mem : Nat → BitVec 32) (k : Nat) :
    readHit (markWords mem (reserveBatches cap events (Global.mk 0 [] false)).written) k=true ↔
      readHit mem k=true ∨ k∈programs.flatten := by
  rw [markWords_exact]
  exact or_congr Iff.rfl ((buffer_pipeline_exact bufCap cap programs events schedule h).mem_iff)

theorem fineChunk_arithmetic_nonwrap (count ctas : Nat) (hn : count≤2468886648)
    (hc : ctas=8 ∨ ctas=16) : count+ctas-1<2^32 ∧ fineChunk count ctas+9216<2^32 := by
  rcases hc with hc|hc <;> subst ctas <;> unfold fineChunk <;> omega

end Gilbreath.Phase1.Buckets
