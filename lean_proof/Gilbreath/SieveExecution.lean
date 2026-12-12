import Gilbreath.WheelEnumeration
import Gilbreath.Phase1Sieve

set_option maxHeartbeats 2000000

namespace Gilbreath.Phase1
open Gilbreath.Wheel

/-- Source Tier1b body with eight independent byte offsets. -/
def unrolledBlock (pq pc b : Nat) : List Nat :=
  (List.range 8).map (fun k => hit pc ⟨b+offset pq pc k,k⟩)

theorem offset_succ (pq pc k : Nat) :
    offset pq pc (k+1)=offset pq pc k+(pq*dq k+carryLut pc k) := by
  simp [offset,List.range_succ,List.map_append,List.sum_append]

theorem scalarRun_succ_right (pq pc k : Nat) (s : State) :
    scalarRun pq pc (k+1) s=scalarStep pq pc (scalarRun pq pc k s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [scalarRun,ih,scalarRun]

theorem unrolled_state_mod (pq pc b k : Nat) :
    scalarRun pq pc k ⟨b,0⟩=⟨b+offset pq pc k,k%8⟩ := by
  induction k with
  | zero => simp [scalarRun,offset]
  | succ k ih =>
    rw [scalarRun_succ_right,ih,offset_succ]
    have hd : dq (k%8)=dq k := by simp [dq]
    have hc : carryLut pc (k%8)=carryLut pc k := by
      simp [carryLut,productResidue,residue,dq,Nat.add_mod]
    simp [scalarStep,hd,hc,Nat.add_mod,Nat.add_assoc]

theorem unrolled_state (pq b : Nat) (pc k : Fin 8) :
    scalarRun pq pc.val k.val ⟨b,0⟩=⟨b+offset pq pc.val k.val,k.val⟩ := by
  rw [unrolled_state_mod,Nat.mod_eq_of_lt k.isLt]

theorem unrolled_next (pq b : Nat) (pc : Fin 8) :
    scalarRun pq pc.val 8 ⟨b,0⟩=⟨b+(30*pq+residue pc.val),0⟩ := by
  rw [unrolled_state_mod,eight_phase_period]

theorem unrolledBlock_exact (pq b : Nat) (pc : Fin 8) :
    unrolledBlock pq pc.val b =
      (List.range 8).map (fun k => hit pc.val (scalarRun pq pc.val k ⟨b,0⟩)) := by
  unfold unrolledBlock
  apply List.map_congr_left
  intro k hk
  rw [unrolled_state pq b pc ⟨k,List.mem_range.mp hk⟩]

theorem offset_strict (pq pc k : Nat) (hpq : 0<pq) : offset pq pc k<offset pq pc (k+1) := by
  rw [offset_succ]
  have hd : ∀ w : Fin 8, 1≤dq w.val := by decide
  have hd' : 1≤dq k := by
    simpa only [dq,Nat.mod_mod] using hd ⟨k%8,Nat.mod_lt _ (by decide)⟩
  have hm := Nat.mul_le_mul (show 1≤pq by omega) hd'
  omega

theorem offset_mono (pq pc : Nat) {i j : Nat} (hij : i≤j) : offset pq pc i≤offset pq pc j := by
  induction j with
  | zero =>
    have hi : i=0 := by omega
    simpa [hi]
  | succ j ih =>
    by_cases hh : i≤j
    · have hs : offset pq pc j≤offset pq pc (j+1) := by rw [offset_succ]; omega
      exact Nat.le_trans (ih hh) hs
    · have he : i=j+1 := by omega
      simp [he]

/-- Every independent offset in the source body lies before its next period. -/
theorem unrolled_offsets_bound (pq : Nat) (hpq : 0<pq) (pc k : Fin 8) :
    offset pq pc.val k.val<30*pq+residue pc.val := by
  have hs := offset_strict pq pc.val k.val hpq
  have hm := offset_mono pq pc.val (show k.val+1≤8 by omega)
  rw [eight_phase_period] at hm
  omega

theorem scalarTrace_full (pq pc finish fuel : Nat) (s : State)
    (hb : ∀ k, k<fuel → (scalarRun pq pc k s).byte<finish) :
    scalarTrace pq pc finish fuel s=
      (List.range fuel).map (fun k => hit pc (scalarRun pq pc k s)) := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    have hs := hb 0 (by omega)
    simp only [scalarRun] at hs
    simp only [scalarTrace,hs,ite_true,List.range_succ_eq_map,List.map_cons,List.map_map,scalarRun]
    rw [ih]
    · rfl
    · intro k hk
      exact hb (k+1) (by omega)

theorem scalarTrace_block (pq b finish : Nat) (pc : Fin 8) (hpq : 0<pq)
    (hb : b+(30*pq+residue pc.val)≤finish) :
    scalarTrace pq pc.val finish 8 ⟨b,0⟩=unrolledBlock pq pc.val b := by
  rw [scalarTrace_full,unrolledBlock_exact]
  intro k hk
  rw [unrolled_state pq b pc ⟨k,hk⟩]
  have ho := unrolled_offsets_bound pq hpq pc ⟨k,hk⟩
  change offset pq pc.val k<30*pq+residue pc.val at ho
  change b+offset pq pc.val k<finish
  omega

/-- Fused operational form of source Tier1b's alignment, full-period body and scalar tail.
The budget counts scalar hits, so an unrolled body consumes exactly eight. -/
def tier1bTrace (pq pc finish : Nat) : Nat → State → List Nat
  | 0, _ => []
  | fuel+1, s =>
    if s.byte<finish then
      if s.phase=0 ∧ s.byte+(30*pq+residue pc)≤finish ∧ 8≤fuel+1 then
        unrolledBlock pq pc s.byte ++
          tier1bTrace pq pc finish (fuel+1-8) ⟨s.byte+(30*pq+residue pc),0⟩
      else hit pc s :: tier1bTrace pq pc finish fuel (scalarStep pq pc s)
    else []
termination_by fuel _s => fuel

theorem tier1bTrace_eq_scalar (pq : Nat) (pc : Fin 8) (finish fuel i : Nat) (hpq : 0<pq) :
    tier1bTrace pq pc.val finish fuel (stateAt (30*pq+residue pc.val) i)=
      scalarTrace pq pc.val finish fuel (stateAt (30*pq+residue pc.val) i) := by
  induction fuel using Nat.strongRecOn generalizing i with
  | ind fuel ih =>
    cases fuel with
    | zero => simp [tier1bTrace,scalarTrace]
    | succ fuel =>
      rw [tier1bTrace]
      split <;> rename_i hc
      · split <;> rename_i hu
        · have hstate : stateAt (30*pq+residue pc.val) i =
              ⟨(stateAt (30*pq+residue pc.val) i).byte,0⟩ := by
            change State.mk _ (i%8)=State.mk _ 0
            simp only [State.mk.injEq,true_and]
            exact ⟨rfl,hu.1⟩
          have hnext : stateAt (30*pq+residue pc.val) (i+8)=
              ⟨(stateAt (30*pq+residue pc.val) i).byte+(30*pq+residue pc.val),0⟩ := by
            rw [← scalarRun_stateAt pq pc 8 i,hstate,unrolled_next pq _ pc]
          rw [← hnext,ih (fuel+1-8) (by omega) (i+8)]
          rw [show fuel+1=8+(fuel+1-8) by omega,scalarTrace_split]
          rw [hstate,scalarTrace_block pq _ finish pc hpq hu.2.1]
          simp only [Nat.add_sub_cancel_left]
        · rw [scalarStep_stateAt,ih fuel (by omega) (i+1)]
          simp only [scalarTrace,hc,ite_true,scalarStep_stateAt]
      · simp only [scalarTrace,hc,ite_false]

theorem tier1b_initialized_complete (pq : Nat) (pc : Fin 8) (L finish x : Nat)
    (hp : 71≤30*pq+residue pc.val) (hpmax : 30*pq+residue pc.val≤1000004096)
    (hL : L≤1000000020000000000) :
    x ∈ (tier1bTrace pq pc.val finish (8*finish)
      (initialState (30*pq+residue pc.val) L)).map decodeHit ↔
    ∃ q, toBit (q%30)<8 ∧ x=(30*pq+residue pc.val)*q ∧ L≤x ∧
      (30*pq+residue pc.val)*(30*pq+residue pc.val)≤x ∧ x<30*finish := by
  have hr := (wheel_finite pc ⟨0,by decide⟩).1
  have hpq : 0<pq := by omega
  rw [initialState_eq_stateAt _ L hp hpmax hL,tier1bTrace_eq_scalar pq pc finish _ _ hpq]
  rw [← initialState_eq_stateAt _ L hp hpmax hL]
  exact initializedTrace_complete pq pc L finish x hp hpmax hL

theorem multiplier_periods (i k : Nat) : multiplier (i+8*k)=multiplier i+30*k := by
  have hd : (i+8*k)/8=i/8+k := by omega
  have hm : (i+8*k)%8=i%8 := by omega
  simp only [multiplier,hd,hm,Nat.mul_add]
  omega

def jumpPeriods (pq pc k : Nat) (s : State) : State :=
  ⟨s.byte+k*(30*pq+residue pc),s.phase⟩

theorem jumpPeriods_stateAt (pq : Nat) (pc : Fin 8) (i k : Nat) :
    jumpPeriods pq pc.val k (stateAt (30*pq+residue pc.val) i)=
      stateAt (30*pq+residue pc.val) (i+8*k) := by
  have hm : (i+8*k)%8=i%8 := by omega
  have hp : (30*pq+residue pc.val)*(30*k)=30*(k*(30*pq+residue pc.val)) := by ac_rfl
  have hd : (30*pq+residue pc.val)*multiplier (i+8*k)/30 =
      (30*pq+residue pc.val)*multiplier i/30+k*(30*pq+residue pc.val) := by
    rw [multiplier_periods,Nat.mul_add,hp,Nat.add_mul_div_left _ _ (by decide : 0<30)]
  simp only [jumpPeriods,stateAt,hd,hm]

/-- Tier1a's first skip loop followed by its marking loop, fused without changing effects. -/
def sliceLoop (pq pc target finish : Nat) : Nat → State → List Nat
  | 0, _ => []
  | fuel+1, s => if s.byte<finish then
      if s.byte<target then sliceLoop pq pc target finish fuel (scalarStep pq pc s)
      else hit pc s :: sliceLoop pq pc target finish fuel (scalarStep pq pc s)
    else []

theorem canonical_hit_byte (pq : Nat) (pc : Fin 8) (i : Nat) :
    hit pc.val (stateAt (30*pq+residue pc.val) i)/8=(stateAt (30*pq+residue pc.val) i).byte := by
  have hb : bitLut pc.val (i%8)<8 := (wheel_finite pc ⟨i%8,Nat.mod_lt _ (by decide)⟩).2.2.1
  change (8*((30*pq+residue pc.val)*multiplier i/30)+bitLut pc.val (i%8))/8=
    (30*pq+residue pc.val)*multiplier i/30
  omega

theorem sliceLoop_eq_filter (pq : Nat) (pc : Fin 8) (target finish fuel i : Nat) :
    sliceLoop pq pc.val target finish fuel (stateAt (30*pq+residue pc.val) i)=
      (scalarTrace pq pc.val finish fuel (stateAt (30*pq+residue pc.val) i)).filter
        (fun h => target≤h/8) := by
  induction fuel generalizing i with
  | zero => rfl
  | succ fuel ih =>
    simp only [sliceLoop,scalarTrace]
    split <;> rename_i hc
    · rw [scalarStep_stateAt,ih]
      rw [List.filter_cons,canonical_hit_byte]
      split <;> rename_i hs
      · simp only [decide_eq_false (by omega : ¬target≤(stateAt (30*pq+residue pc.val) i).byte)]
        rfl
      · simp only [decide_eq_true (by omega : target≤(stateAt (30*pq+residue pc.val) i).byte)]
        rfl
    · rfl

theorem sliceLoop_complete (pq : Nat) (pc : Fin 8) (target finish i h : Nat)
    (hp : 0<30*pq+residue pc.val) :
    h∈sliceLoop pq pc.val target finish (8*finish) (stateAt (30*pq+residue pc.val) i) ↔
    ∃ j, i≤j ∧ target≤(stateAt (30*pq+residue pc.val) j).byte ∧
      (stateAt (30*pq+residue pc.val) j).byte<finish ∧
      h=hit pc.val (stateAt (30*pq+residue pc.val) j) := by
  rw [sliceLoop_eq_filter,List.mem_filter]
  simp only [decide_eq_true_eq,scalarTrace_complete pq pc finish i h hp]
  constructor
  · rintro ⟨⟨j,hj,hb,he⟩,ht⟩
    subst h
    rw [canonical_hit_byte] at ht
    exact ⟨j,hj,ht,hb,rfl⟩
  · rintro ⟨j,hj,ht,hb,he⟩
    refine ⟨⟨j,hj,hb,he⟩,?_⟩
    rw [he,canonical_hit_byte]
    exact ht

/-- Actual floor-period jump and subsequent scalar seek, for one thread's slice. -/
def tier1aTrace (pq pc target finish : Nat) (s : State) : List Nat :=
  let periods := periodQuotient (target-s.byte) (30*pq+residue pc)
  sliceLoop pq pc target finish (8*finish) (jumpPeriods pq pc periods s)

theorem tier1aTrace_complete (pq : Nat) (pc : Fin 8) (target finish i h : Nat)
    (hpq : 0<pq) (hi : (stateAt (30*pq+residue pc.val) i).byte≤target)
    (hdelta : target-(stateAt (30*pq+residue pc.val) i).byte<2^32) :
    h∈tier1aTrace pq pc.val target finish (stateAt (30*pq+residue pc.val) i) ↔
      h∈sliceLoop pq pc.val target finish (8*finish) (stateAt (30*pq+residue pc.val) i) := by
  have hp : 0<30*pq+residue pc.val := by omega
  let k := periodQuotient (target-(stateAt (30*pq+residue pc.val) i).byte) (30*pq+residue pc.val)
  have hdest := (period_jump_no_overshoot (stateAt (30*pq+residue pc.val) i).byte target
    (30*pq+residue pc.val) hp hi hdelta).1
  have hjump := jumpPeriods_stateAt pq pc i k
  have hdest' : (stateAt (30*pq+residue pc.val) (i+8*k)).byte≤target := by
    rw [←hjump]
    exact hdest
  unfold tier1aTrace
  change h∈sliceLoop pq pc.val target finish (8*finish)
    (jumpPeriods pq pc.val k (stateAt (30*pq+residue pc.val) i)) ↔ _
  rw [hjump,sliceLoop_complete pq pc target finish _ h hp,sliceLoop_complete pq pc target finish _ h hp]
  constructor
  · rintro ⟨j,hj,ht,hb,he⟩
    exact ⟨j,by omega,ht,hb,he⟩
  · rintro ⟨j,hj,ht,hb,he⟩
    have hnot : i+8*k≤j := by
      by_cases hc : i+8*k≤j
      · exact hc
      · have hs := scalarStep_positive pq pc.val (stateAt (30*pq+residue pc.val) j) hpq (Nat.mod_lt _ (by decide))
        rw [scalarStep_stateAt] at hs
        have hm := stateAt_byte_mono (30*pq+residue pc.val) (show j+1≤i+8*k by omega)
        omega
    exact ⟨j,hnot,ht,hb,he⟩

theorem tier1aTrace_complete_all (pq : Nat) (pc : Fin 8) (target finish i h : Nat)
    (hpq : 0<pq) (hdelta : target-(stateAt (30*pq+residue pc.val) i).byte<2^32) :
    h∈tier1aTrace pq pc.val target finish (stateAt (30*pq+residue pc.val) i) ↔
      h∈sliceLoop pq pc.val target finish (8*finish) (stateAt (30*pq+residue pc.val) i) := by
  by_cases hi : (stateAt (30*pq+residue pc.val) i).byte≤target
  · exact tier1aTrace_complete pq pc target finish i h hpq hi hdelta
  · have hz : target-(stateAt (30*pq+residue pc.val) i).byte=0 := by omega
    have hq : periodQuotient 0 (30*pq+residue pc.val)=0 := by
      rw [periodQuotient_exact _ _ (by omega) (by decide)]
      exact Nat.zero_div _
    simp only [tier1aTrace,hz,hq,jumpPeriods,Nat.zero_mul,Nat.add_zero]

/-- Byte threshold and decoded integer threshold agree for every encoded wheel hit. -/
theorem decodeHit_threshold (h target : Nat) : target≤h/8 ↔ 30*target≤decodeHit h := by
  have hr := (wheel_finite ⟨h%8,Nat.mod_lt _ (by decide)⟩ ⟨0,by decide⟩).1
  change residue (h%8)<30 at hr
  unfold decodeHit
  omega

theorem sliceLoop_decoded (pq : Nat) (pc : Fin 8) (target finish fuel i x : Nat) :
    x∈(sliceLoop pq pc.val target finish fuel (stateAt (30*pq+residue pc.val) i)).map decodeHit ↔
    x∈(scalarTrace pq pc.val finish fuel (stateAt (30*pq+residue pc.val) i)).map decodeHit ∧
      30*target≤x := by
  rw [sliceLoop_eq_filter]
  constructor
  · intro hm
    rcases List.mem_map.mp hm with ⟨h,hh,hx⟩
    rcases List.mem_filter.mp hh with ⟨hmem,hb⟩
    have ht : target≤h/8 := of_decide_eq_true hb
    exact ⟨List.mem_map.mpr ⟨h,hmem,hx⟩,by rw [←hx];exact (decodeHit_threshold h target).mp ht⟩
  · rintro ⟨hm,ht⟩
    rcases List.mem_map.mp hm with ⟨h,hh,hx⟩
    apply List.mem_map.mpr
    refine ⟨h,List.mem_filter.mpr ⟨hh,?_⟩,hx⟩
    apply decide_eq_true
    apply (decodeHit_threshold h target).mpr
    simpa only [hx] using ht

theorem tier1a_initialized_complete (pq : Nat) (pc : Fin 8) (base target finish x : Nat)
    (hp : 71≤30*pq+residue pc.val) (hpmax : 30*pq+residue pc.val≤1000004096)
    (hbase : 30*base≤1000000020000000000) (hbt : base≤target) (ht : target≤base+65536) :
    x∈(tier1aTrace pq pc.val target finish
      (initialState (30*pq+residue pc.val) (30*base))).map decodeHit ↔
    ∃ q, toBit (q%30)<8 ∧ x=(30*pq+residue pc.val)*q ∧ 30*target≤x ∧
      (30*pq+residue pc.val)*(30*pq+residue pc.val)≤x ∧ x<30*finish := by
  let p := 30*pq+residue pc.val
  have hr := (wheel_finite pc ⟨0,by decide⟩).1
  have hpq : 0<pq := by omega
  have hp0 : 0<p := by dsimp [p]; omega
  have he := initialState_eq_stateAt p (30*base) hp hpmax hbase
  have hlo := (init_product_lower p (30*base) hp0).1
  have hbyte : base≤(stateAt p (startRank p (30*base))).byte := by
    change base≤p*multiplier (startRank p (30*base))/30
    rw [multiplier_startRank]
    omega
  have hd : target-(stateAt p (startRank p (30*base))).byte<2^32 := by omega
  have hmem : ∀ h, h∈tier1aTrace pq pc.val target finish (initialState p (30*base)) ↔
      h∈sliceLoop pq pc.val target finish (8*finish) (stateAt p (startRank p (30*base))) := by
    intro h
    rw [he]
    exact tier1aTrace_complete_all pq pc target finish _ h hpq hd
  have hmap : x∈(tier1aTrace pq pc.val target finish (initialState p (30*base))).map decodeHit ↔
      x∈(sliceLoop pq pc.val target finish (8*finish) (stateAt p (startRank p (30*base)))).map decodeHit := by
    simp only [List.mem_map,hmem]
  rw [hmap,sliceLoop_decoded,←he,initializedTrace_complete pq pc (30*base) finish x hp hpmax hbase]
  constructor
  · rintro ⟨⟨q,hq,hx,hL,hp2,hH⟩,hTarget⟩
    exact ⟨q,hq,hx,hTarget,hp2,hH⟩
  · rintro ⟨q,hq,hx,hTarget,hp2,hH⟩
    exact ⟨⟨q,hq,hx,by omega,hp2,hH⟩,hTarget⟩

/-- Emitted source hits for a byte interval; initialization is the Barrett routine. -/
def intervalTrace (pq pc lo hi : Nat) : List Nat :=
  scalarTrace pq pc hi (8*hi) (initialState (30*pq+residue pc) (30*lo))

theorem intervalTrace_complete (pq : Nat) (pc : Fin 8) (lo hi x : Nat)
    (hp : 71≤30*pq+residue pc.val) (hpmax : 30*pq+residue pc.val≤1000004096)
    (hlo : 30*lo≤1000000020000000000) :
    x ∈ (intervalTrace pq pc.val lo hi).map decodeHit ↔
    ∃ q, toBit (q%30)<8 ∧ x=(30*pq+residue pc.val)*q ∧ 30*lo≤x ∧
      (30*pq+residue pc.val)*(30*pq+residue pc.val)≤x ∧ x<30*hi :=
  initializedTrace_complete pq pc (30*lo) hi x hp hpmax hlo

/-- Source cyclic scatter order: suffix starting at split, then prefix from lo. -/
def cyclicTrace (pq pc lo split hi : Nat) : List Nat :=
  intervalTrace pq pc split hi ++ intervalTrace pq pc lo split

theorem cyclicTrace_complete (pq : Nat) (pc : Fin 8) (lo split hi x : Nat)
    (hp : 71≤30*pq+residue pc.val) (hpmax : 30*pq+residue pc.val≤1000004096)
    (hlo : 30*lo≤1000000020000000000) (hsplit : 30*split≤1000000020000000000)
    (hls : lo≤split) (hsh : split≤hi) :
    x ∈ (cyclicTrace pq pc.val lo split hi).map decodeHit ↔
      x ∈ (intervalTrace pq pc.val lo hi).map decodeHit := by
  simp only [cyclicTrace,List.map_append,List.mem_append,
    intervalTrace_complete pq pc split hi x hp hpmax hsplit,
    intervalTrace_complete pq pc lo split x hp hpmax hlo,
    intervalTrace_complete pq pc lo hi x hp hpmax hlo]
  constructor
  · intro hh
    rcases hh with ⟨q,hq,hx,hL,hp2,hH⟩|⟨q,hq,hx,hL,hp2,hH⟩
    · exact ⟨q,hq,hx,by omega,hp2,hH⟩
    · exact ⟨q,hq,hx,hL,hp2,by omega⟩
  · rintro ⟨q,hq,hx,hL,hp2,hH⟩
    by_cases hc : 30*split≤x
    · exact Or.inl ⟨q,hq,hx,hc,hp2,hH⟩
    · exact Or.inr ⟨q,hq,hx,hL,hp2,by omega⟩

theorem intervalTrace_nodup (pq : Nat) (pc : Fin 8) (lo hi : Nat)
    (hp : 71≤30*pq+residue pc.val) (hpmax : 30*pq+residue pc.val≤1000004096)
    (hlo : 30*lo≤1000000020000000000) : (intervalTrace pq pc.val lo hi).Nodup := by
  unfold intervalTrace
  rw [initialState_eq_stateAt _ (30*lo) hp hpmax hlo]
  exact scalarTrace_nodup pq pc hi (8*hi) _ (by omega)

theorem cyclicTrace_nodup (pq : Nat) (pc : Fin 8) (lo split hi : Nat)
    (hp : 71≤30*pq+residue pc.val) (hpmax : 30*pq+residue pc.val≤1000004096)
    (hlo : 30*lo≤1000000020000000000) (hsplit : 30*split≤1000000020000000000) :
    (cyclicTrace pq pc.val lo split hi).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨intervalTrace_nodup pq pc split hi hp hpmax hsplit,intervalTrace_nodup pq pc lo split hp hpmax hlo,?_⟩
  intro a ha b hb he
  have hA := (intervalTrace_complete pq pc split hi (decodeHit a) hp hpmax hsplit).mp
    (List.mem_map.mpr ⟨a,ha,rfl⟩)
  have hB := (intervalTrace_complete pq pc lo split (decodeHit b) hp hpmax hlo).mp
    (List.mem_map.mpr ⟨b,hb,rfl⟩)
  rcases hA with ⟨qa,hqa,hxa,hLa,hpa,hHa⟩
  rcases hB with ⟨qb,hqb,hxb,hLb,hpb,hHb⟩
  rw [he] at hLa
  omega

/-- Cyclic scatter preserves not only the hit set but its exact multiplicity. -/
theorem cyclicTrace_perm (pq : Nat) (pc : Fin 8) (lo split hi : Nat)
    (hp : 71≤30*pq+residue pc.val) (hpmax : 30*pq+residue pc.val≤1000004096)
    (hlo : 30*lo≤1000000020000000000) (hsplit : 30*split≤1000000020000000000)
    (hls : lo≤split) (hsh : split≤hi) :
    (cyclicTrace pq pc.val lo split hi).Perm (intervalTrace pq pc.val lo hi) := by
  apply (List.perm_ext_iff_of_nodup (cyclicTrace_nodup pq pc lo split hi hp hpmax hlo hsplit)
    (intervalTrace_nodup pq pc lo hi hp hpmax hlo)).mpr
  intro h
  have hh := cyclicTrace_complete pq pc lo split hi (decodeHit h) hp hpmax hlo hsplit hls hsh
  constructor
  · intro hm
    have hx := hh.mp (List.mem_map.mpr ⟨h,hm,rfl⟩)
    rcases List.mem_map.mp hx with ⟨k,hk,he⟩
    have he' := decodeHit_injective he
    simpa only [he'] using hk
  · intro hm
    have hx := hh.mpr (List.mem_map.mpr ⟨h,hm,rfl⟩)
    rcases List.mem_map.mp hx with ⟨k,hk,he⟩
    have he' := decodeHit_injective he
    simpa only [he'] using hk

/-- Sequential semantics of atomicOr's set effect; concurrency is not assumed. -/
def markOne (marked : Nat → Bool) (h : Nat) : Nat → Bool :=
  fun k => if k=h then true else marked k

def markTrace (marked : Nat → Bool) (trace : List Nat) : Nat → Bool :=
  trace.foldl markOne marked

theorem markTrace_exact (marked : Nat → Bool) (trace : List Nat) (k : Nat) :
    markTrace marked trace k=true ↔ marked k=true ∨ k∈trace := by
  induction trace generalizing marked with
  | nil => simp [markTrace]
  | cons h trace ih =>
    change markTrace (markOne marked h) trace k=true ↔ _
    rw [ih]
    by_cases hk : k=h <;> simp [markOne,hk]

theorem marking_permutation (a b : List Nat) (h : ∀ k, k∈a ↔ k∈b)
    (seed : Nat → Bool) (k : Nat) : markTrace seed a k=markTrace seed b k := by
  have hh : (markTrace seed a k=true) ↔ (markTrace seed b k=true) := by
    rw [markTrace_exact,markTrace_exact,h]
  cases ha : markTrace seed a k <;> cases hb : markTrace seed b k <;> simp_all

theorem decoded_interval_marking (pq : Nat) (pc : Fin 8) (lo hi x : Nat)
    (hp : 71≤30*pq+residue pc.val) (hpmax : 30*pq+residue pc.val≤1000004096)
    (hlo : 30*lo≤1000000020000000000) :
    markTrace (fun _ => false) ((intervalTrace pq pc.val lo hi).map decodeHit) x=true ↔
    ∃ q, toBit (q%30)<8 ∧ x=(30*pq+residue pc.val)*q ∧ 30*lo≤x ∧
      (30*pq+residue pc.val)*(30*pq+residue pc.val)≤x ∧ x<30*hi := by
  rw [markTrace_exact]
  simpa using intervalTrace_complete pq pc lo hi x hp hpmax hlo

/-- Actual shared-memory word update used by Tier1b and bucket consumption. -/
def markWord (mem : Nat → BitVec 32) (h : Nat) : Nat → BitVec 32 :=
  fun w => if w=hitWord h then mem w ||| ((1 : BitVec 32) <<< (h%32)) else mem w

def readHit (mem : Nat → BitVec 32) (h : Nat) : Bool :=
  (mem (hitWord h)).getLsbD (h%32)

def markWords (mem : Nat → BitVec 32) (trace : List Nat) : Nat → BitVec 32 :=
  trace.foldl markWord mem

theorem single_mask_bit (b j : Nat) (hb : b<32) (hj : j<32) :
    (((1 : BitVec 32) <<< b).getLsbD j)=decide (j=b) := by
  have hh : ∀ b j : Fin 32,
      (((1 : BitVec 32) <<< b.val).getLsbD j.val)=decide (j.val=b.val) := by decide
  exact hh ⟨b,hb⟩ ⟨j,hj⟩

theorem hitWord_bit_injective (h k : Nat) (hw : hitWord h=hitWord k) (hb : h%32=k%32) : h=k := by
  unfold hitWord at hw
  omega

theorem markWord_exact (mem : Nat → BitVec 32) (h k : Nat) :
    readHit (markWord mem h) k = (readHit mem k || decide (k=h)) := by
  unfold readHit markWord
  by_cases hw : hitWord k=hitWord h
  · rw [if_pos hw,BitVec.getLsbD_or,single_mask_bit _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]
    have he : k%32=h%32 ↔ k=h := by
      constructor
      · exact hitWord_bit_injective k h hw
      · intro he;rw [he]
    simp only [he]
  · have hne : k≠h := by intro he; subst k; exact hw rfl
    simp only [hw,ite_false,hne,decide_false,Bool.or_false]

theorem markWords_exact (mem : Nat → BitVec 32) (trace : List Nat) (k : Nat) :
    readHit (markWords mem trace) k=true ↔ readHit mem k=true ∨ k∈trace := by
  induction trace generalizing mem with
  | nil => simp [markWords]
  | cons h trace ih =>
    change readHit (markWords (markWord mem h) trace) k=true ↔ _
    rw [ih,markWord_exact]
    simp only [Bool.or_eq_true,decide_eq_true_eq,List.mem_cons,or_assoc]

end Gilbreath.Phase1
