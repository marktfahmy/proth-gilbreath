import Gilbreath.Phase1Host
import Gilbreath.Phase2Host

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace Gilbreath.SuperSegment
open Gilbreath Gilbreath.Problem Gilbreath.Phase1Host Gilbreath.HostCoverage

/-- Explicitly projected source result: exact phase1 fields, computed fast phase2
summary and the source sticky32-bit OR flags. G and digest are not claimed. -/
structure Result where
  phase1 : Phase1Host.Result
  phase2 : Phase2Host.Summary
  totalGaps : Nat
  coreGaps : Nat
  overflow : BitVec 32
  unresolved : BitVec 32

def input (r : Phase1Host.Result) : Nat → Nat := fun i => r.flatGaps[i]!

def runSuper (ps : List Nat) (base core halo limit : Nat) (cfg : Nat → GpuSieveExecution.Config)
    (effS0 maxSteps : Nat) (denseOther : Nat → Nat → Nat) (stale : Nat → Nat → Nat → Nat)
    (queueOrder : List Nat) (initialGapCapacity : Nat := 160000) : Result :=
  let p1:=runPhase1 ps base core halo limit cfg initialGapCapacity
  let total:=p1.metadata.total-1
  let p2:=Phase2Host.runPhase2 (input p1) total p1.coreGaps (decide (0<halo)) effS0 maxSteps denseOther stale queueOrder
  ⟨p1,p2,total,p1.coreGaps,(Phase2Host.flagWord p1.flags)|||p2.overflow,p2.unresolved⟩

def listHalfGap (ps : List Nat) (j : Nat) : Nat := (ps[j+1]!-ps[j]!)/2

theorem halfGaps_cons_cons (a b : Nat) (ps : List Nat) :
    Extraction.halfGaps (a::b::ps)=Extraction.halfGap a b::Extraction.halfGaps (b::ps) := rfl

/-- Every flat-gap index is derived from the literal source pair sequence. -/
theorem halfGaps_get (ps : List Nat) (j : Nat) (hj : j+1<ps.length) :
    (Extraction.halfGaps ps)[j]! = listHalfGap ps j := by
  induction ps generalizing j with
  | nil => simp at hj
  | cons a ps ih =>
    cases ps with
    | nil => simp at hj
    | cons b ps =>
      cases j with
      | zero => rfl
      | succ j =>
        rw [halfGaps_cons_cons,List.getElem!_cons_succ]
        have hh := ih j (by simp only [List.length_cons] at hj ⊢;omega)
        simpa only [listHalfGap,List.getElem!_cons_succ] using hh

theorem source_flags (ps : List Nat) (base core halo limit : Nat) (cfg : Nat → GpuSieveExecution.Config)
    (effS0 maxSteps : Nat) (denseOther : Nat → Nat → Nat) (stale : Nat → Nat → Nat → Nat)
    (order : List Nat) (gapCap : Nat)
    (ho : (runSuper ps base core halo limit cfg effS0 maxSteps denseOther stale order gapCap).overflow=0#32) :
    (runSuper ps base core halo limit cfg effS0 maxSteps denseOther stale order gapCap).phase1.flags=false ∧
    (runSuper ps base core halo limit cfg effS0 maxSteps denseOther stale order gapCap).phase2.overflow=0#32 := by
  have hh := BitVec.or_eq_zero_iff.mp ho
  exact ⟨(Phase2Host.flagWord_zero _).mp hh.1,hh.2⟩

theorem phase1_totalGaps (ps : List Nat) (base core halo limit : Nat) (cfg : Nat → GpuSieveExecution.Config)
    (gapCap : Nat) (hf : (runPhase1 ps base core halo limit cfg gapCap).flags=false) :
    (runPhase1 ps base core halo limit cfg gapCap).metadata.total-1=
      (runPhase1 ps base core halo limit cfg gapCap).flatGaps.length := by
  have hm := (runPhase1_metadata ps base core halo limit cfg gapCap).1
  rw [runPhase1_flatGaps _ _ _ _ _ _ _ hf,Extraction.halfGaps_length,hm]

theorem coreGapCount_bound (hasHalo : Bool) (c h : Nat) :
    Extraction.coreGapCount hasHalo c h≤c+h-1 := by
  unfold Extraction.coreGapCount
  cases hasHalo <;> by_cases hh : 0<h <;> simp [hh] <;> omega

theorem phase1_core_le_total (ps : List Nat) (base core halo limit : Nat) (cfg : Nat → GpuSieveExecution.Config)
    (gapCap : Nat) :
    (runPhase1 ps base core halo limit cfg gapCap).coreGaps≤
      (runPhase1 ps base core halo limit cfg gapCap).metadata.total-1 := by
  have hc := runPhase1_counts_sum ps base core halo limit cfg gapCap
  have hm := (runPhase1_metadata ps base core halo limit cfg gapCap).1
  have hb := coreGapCount_bound (decide (0<halo))
    (runPhase1 ps base core halo limit cfg gapCap).corePrimes
    (runPhase1 ps base core halo limit cfg gapCap).haloPrimes
  change (runPhase1 ps base core halo limit cfg gapCap).coreGaps≤_ at hb
  dsimp only at hc
  omega

theorem phase1_noHalo_total (ps : List Nat) (base core limit : Nat) (cfg : Nat → GpuSieveExecution.Config) (gapCap : Nat) :
    (runPhase1 ps base core 0 limit cfg gapCap).coreGaps=
      (runPhase1 ps base core 0 limit cfg gapCap).metadata.total-1 := by
  have hh := runPhase1_metadata ps base core 0 limit cfg gapCap
  have hlen : (runPhase1 ps base core 0 limit cfg gapCap).segments.length=core := by
    simp only [runPhase1,rawSegments,List.length_map,List.length_range,Nat.add_zero]
  have hdrop : (runPhase1 ps base core 0 limit cfg gapCap).segments.drop core=[] := by
    simpa only [hlen] using (List.drop_length (l:=(runPhase1 ps base core 0 limit cfg gapCap).segments))
  have hhalo : (runPhase1 ps base core 0 limit cfg gapCap).haloPrimes=0 := by
    rw [hh.2.2,hdrop]
    rfl
  have hc := runPhase1_counts_sum ps base core 0 limit cfg gapCap
  have he := runPhase1_core_gap_count ps base core 0 limit cfg gapCap
  dsimp only at hc he
  simp only [show ¬0<(0:Nat) by decide,false_and,ite_false] at he
  rw [he]
  omega

theorem phase1_input_pair (ps : List Nat) (base core halo limit : Nat) (cfg : Nat → GpuSieveExecution.Config)
    (gapCap j : Nat) (hf : (runPhase1 ps base core halo limit cfg gapCap).flags=false)
    (hj : j<(runPhase1 ps base core halo limit cfg gapCap).metadata.total-1) :
    input (runPhase1 ps base core halo limit cfg gapCap) j=
      listHalfGap (runPhase1 ps base core halo limit cfg gapCap).primeList j := by
  unfold input
  rw [runPhase1_flatGaps _ _ _ _ _ _ _ hf]
  apply halfGaps_get
  have hm := (runPhase1_metadata ps base core halo limit cfg gapCap).1
  omega

theorem phase1_row_pair (ps : List Nat) (base core halo limit : Nat) (cfg : Nat → GpuSieveExecution.Config)
    (gapCap s i : Nat) (hf : (runPhase1 ps base core halo limit cfg gapCap).flags=false)
    (hi : i+s<(runPhase1 ps base core halo limit cfg gapCap).metadata.total-1) :
    row (input (runPhase1 ps base core halo limit cfg gapCap)) s i=
      row (listHalfGap (runPhase1 ps base core halo limit cfg gapCap).primeList) s i := by
  apply row_locality
  intro j hlo hhi
  exact phase1_input_pair ps base core halo limit cfg gapCap j hf (by omega)


def QueueOrder (r : Phase1Host.Result) (halo effS0 : Nat) (order : List Nat) : Prop :=
  order.Perm (Phase2Host.queue (input r) (r.metadata.total-1) r.coreGaps (decide (0<halo)) effS0)

theorem runSuper_positive (ps : List Nat) (base core halo limit : Nat) (cfg : Nat → GpuSieveExecution.Config)
    (effS0 maxSteps : Nat) (denseOther : Nat → Nat → Nat) (stale : Nat → Nat → Nat → Nat)
    (order : List Nat) (gapCap : Nat) :
    1≤(runSuper ps base core halo limit cfg effS0 maxSteps denseOther stale order gapCap).phase2.K :=
  Phase2Host.runPhase2_positive _ _ _ _ _ _ _ _ _

theorem runSuper_raw_sound_at (ps : List Nat) (base core halo limit : Nat) (cfg : Nat → GpuSieveExecution.Config)
    (effS0 maxSteps : Nat) (denseOther : Nat → Nat → Nat) (stale : Nat → Nat → Nat → Nat)
    (order : List Nat) (gapCap : Nat)
    (hq : QueueOrder (runPhase1 ps base core halo limit cfg gapCap) halo effS0 order)
    (heff : effS0=256 ∨ effS0=384)
    (ho : (runSuper ps base core halo limit cfg effS0 maxSteps denseOther stale order gapCap).overflow=0#32)
    (hu : (runSuper ps base core halo limit cfg effS0 maxSteps denseOther stale order gapCap).unresolved=0#32)
    (K : Nat) (hK : (runSuper ps base core halo limit cfg effS0 maxSteps denseOther stale order gapCap).phase2.K≤K)
    (hmax : K≤4096) :
    let r:=runSuper ps base core halo limit cfg effS0 maxSteps denseOther stale order gapCap
    BinaryOn (row (input r.phase1) (K-1)) 0 (Phase2Host.certifiedLength r.totalGaps r.coreGaps (decide (0<halo)) K) := by
  have hf := source_flags ps base core halo limit cfg effS0 maxSteps denseOther stale order gapCap ho
  have htotal := phase1_totalGaps ps base core halo limit cfg gapCap hf.1
  have hbound : ∀i, i<(runPhase1 ps base core halo limit cfg gapCap).metadata.total-1 →
      input (runPhase1 ps base core halo limit cfg gapCap) i≤2048 := by
    intro i hi
    rw [htotal] at hi
    exact runPhase1_input_bound ps base core halo limit cfg gapCap hf.1 i hi
  have hfinal : decide (0<halo)=false →
      (runPhase1 ps base core halo limit cfg gapCap).coreGaps=
        (runPhase1 ps base core halo limit cfg gapCap).metadata.total-1 := by
    intro hh
    have hz : halo=0 := by
      have hn : ¬0<halo := of_decide_eq_false hh
      omega
    subst halo
    exact phase1_noHalo_total ps base core limit cfg gapCap
  exact Phase2Host.runPhase2_sound_at (input (runPhase1 ps base core halo limit cfg gapCap))
    _ _ _ effS0 maxSteps denseOther stale order hq heff hbound
    (phase1_core_le_total ps base core halo limit cfg gapCap) hfinal hu hf.2 K hK hmax

theorem runSuper_window_sound_at (ps : List Nat) (base core halo limit : Nat) (cfg : Nat → GpuSieveExecution.Config)
    (effS0 maxSteps : Nat) (denseOther : Nat → Nat → Nat) (stale : Nat → Nat → Nat → Nat)
    (order : List Nat) (gapCap : Nat)
    (hq : QueueOrder (runPhase1 ps base core halo limit cfg gapCap) halo effS0 order)
    (heff : effS0=256 ∨ effS0=384)
    (ho : (runSuper ps base core halo limit cfg effS0 maxSteps denseOther stale order gapCap).overflow=0#32)
    (hu : (runSuper ps base core halo limit cfg effS0 maxSteps denseOther stale order gapCap).unresolved=0#32)
    (K : Nat) (hK : (runSuper ps base core halo limit cfg effS0 maxSteps denseOther stale order gapCap).phase2.K≤K)
    (hmax : K≤4096) :
    let r:=runSuper ps base core halo limit cfg effS0 maxSteps denseOther stale order gapCap
    BinaryOn (row (listHalfGap r.phase1.primeList) (K-1)) 0
      (Phase2Host.certifiedLength r.totalGaps r.coreGaps (decide (0<halo)) K) := by
  have hf := (source_flags ps base core halo limit cfg effS0 maxSteps denseOther stale order gapCap ho).1
  have hb := runSuper_raw_sound_at ps base core halo limit cfg effS0 maxSteps denseOther stale order gapCap hq heff ho hu K hK hmax
  dsimp only at hb ⊢
  intro i hilo hihi
  have hvalid : i+(K-1)<(runPhase1 ps base core halo limit cfg gapCap).metadata.total-1 := by
    have hc : i<Phase2Host.certifiedLength
        ((runPhase1 ps base core halo limit cfg gapCap).metadata.total-1)
        (runPhase1 ps base core halo limit cfg gapCap).coreGaps (decide (0<halo)) K := by
      simpa only [runSuper,Nat.zero_add] using hihi
    unfold Phase2Host.certifiedLength at hc
    split at hc <;> omega
  have hrow := phase1_row_pair ps base core halo limit cfg gapCap (K-1) i hf hvalid
  change row (listHalfGap (runPhase1 ps base core halo limit cfg gapCap).primeList) (K-1) i≤1
  rw [←hrow]
  exact hb i hilo hihi

theorem runSuper_exact (ps : List Nat) (cover base core halo limit : Nat) (cfg : Nat → GpuSieveExecution.Config)
    (effS0 maxSteps : Nat) (denseOther : Nat → Nat → Nat) (stale : Nat → Nat → Nat → Nat)
    (order : List Nat) (gapCap : Nat) (hin : Inputs ps cover base core halo limit cfg)
    (ho : (runSuper ps base core halo limit cfg effS0 maxSteps denseOther stale order gapCap).overflow=0#32) :
    let r:=runSuper ps base core halo limit cfg effS0 maxSteps denseOther stale order gapCap
    r.phase1.primeList=primeInterval (30*base) (windowH base (core+halo) limit) ∧
    r.phase1.flatGaps=Extraction.halfGaps (primeInterval (30*base) (windowH base (core+halo) limit)) ∧
    r.phase1.corePrimes=(primeInterval (30*base) (windowH base core limit)).length ∧
    r.phase1.haloPrimes=(primeInterval (windowH base core limit) (windowH base (core+halo) limit)).length ∧
    r.totalGaps=r.phase1.primeList.length-1 ∧ r.totalGaps=r.phase1.flatGaps.length ∧
    r.coreGaps≤r.totalGaps ∧ (∀i, i<r.totalGaps → input r.phase1 i≤2048) := by
  have hf := (source_flags ps base core halo limit cfg effS0 maxSteps denseOther stale order gapCap ho).1
  have hs := runPhase1_success ps cover base core halo limit cfg gapCap hin hf
  have ht := phase1_totalGaps ps base core halo limit cfg gapCap hf
  have hm := (runPhase1_metadata ps base core halo limit cfg gapCap).1
  refine ⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.1,?_,ht,phase1_core_le_total ps base core halo limit cfg gapCap,?_⟩
  · change (runPhase1 ps base core halo limit cfg gapCap).metadata.total-1=
      (runPhase1 ps base core halo limit cfg gapCap).primeList.length-1
    rw [hm]
  · intro i hi
    change i<(runPhase1 ps base core halo limit cfg gapCap).metadata.total-1 at hi
    rw [ht] at hi
    exact runPhase1_input_bound ps base core halo limit cfg gapCap hf i hi

/-- Any target K from the reported local K through4096 is certified on the
retained window domain. The halo branch uses actual retained tile cones. -/
theorem runSuper_settled_at (ps : List Nat) (cover base core halo limit : Nat) (cfg : Nat → GpuSieveExecution.Config)
    (effS0 maxSteps : Nat) (denseOther : Nat → Nat → Nat) (stale : Nat → Nat → Nat → Nat)
    (order : List Nat) (gapCap : Nat) (hin : Inputs ps cover base core halo limit cfg)
    (hq : QueueOrder (runPhase1 ps base core halo limit cfg gapCap) halo effS0 order)
    (heff : effS0=256 ∨ effS0=384)
    (ho : (runSuper ps base core halo limit cfg effS0 maxSteps denseOther stale order gapCap).overflow=0#32)
    (hu : (runSuper ps base core halo limit cfg effS0 maxSteps denseOther stale order gapCap).unresolved=0#32)
    (K : Nat) (hK : (runSuper ps base core halo limit cfg effS0 maxSteps denseOther stale order gapCap).phase2.K≤K)
    (hmax : K≤4096) :
    let r:=runSuper ps base core halo limit cfg effS0 maxSteps denseOther stale order gapCap
    BinaryOn (row (listHalfGap (primeInterval (30*base) (windowH base (core+halo) limit))) (K-1)) 0
      (Phase2Host.certifiedLength r.totalGaps r.coreGaps (decide (0<halo)) K) := by
  have hb := runSuper_window_sound_at ps base core halo limit cfg effS0 maxSteps denseOther stale order gapCap hq heff ho hu K hK hmax
  have hp := (runSuper_exact ps cover base core halo limit cfg effS0 maxSteps denseOther stale order gapCap hin ho).1
  dsimp only at hb ⊢
  rw [hp] at hb
  exact hb


theorem phase1_halo_extent (ps : List Nat) (base core halo limit : Nat) (cfg : Nat → GpuSieveExecution.Config)
    (gapCap K : Nat) (hh : 0<halo) (hK : 1≤K)
    (hhalo : K≤(runPhase1 ps base core halo limit cfg gapCap).haloPrimes) :
    (runPhase1 ps base core halo limit cfg gapCap).coreGaps=
      (runPhase1 ps base core halo limit cfg gapCap).corePrimes ∧
    (runPhase1 ps base core halo limit cfg gapCap).coreGaps+(K-1)≤
      (runPhase1 ps base core halo limit cfg gapCap).metadata.total-1 := by
  have he := runPhase1_core_gap_count ps base core halo limit cfg gapCap
  have hc := runPhase1_counts_sum ps base core halo limit cfg gapCap
  have hm := (runPhase1_metadata ps base core halo limit cfg gapCap).1
  dsimp only at he hc
  rw [ite_eq_left ⟨hh,by omega⟩] at he
  exact ⟨he,by omega⟩

/-- Nonfinal source windows certify the complete core at every global target K,
provided the checked halo contains at least K actual primes. -/
theorem runSuper_halo_settled_at (ps : List Nat) (cover base core halo limit : Nat) (cfg : Nat → GpuSieveExecution.Config)
    (effS0 maxSteps : Nat) (denseOther : Nat → Nat → Nat) (stale : Nat → Nat → Nat → Nat)
    (order : List Nat) (gapCap : Nat) (hin : Inputs ps cover base core halo limit cfg)
    (hq : QueueOrder (runPhase1 ps base core halo limit cfg gapCap) halo effS0 order)
    (heff : effS0=256 ∨ effS0=384)
    (ho : (runSuper ps base core halo limit cfg effS0 maxSteps denseOther stale order gapCap).overflow=0#32)
    (hu : (runSuper ps base core halo limit cfg effS0 maxSteps denseOther stale order gapCap).unresolved=0#32)
    (K : Nat) (hK : (runSuper ps base core halo limit cfg effS0 maxSteps denseOther stale order gapCap).phase2.K≤K)
    (hmax : K≤4096) (hh : 0<halo)
    (hhalo : K≤(runPhase1 ps base core halo limit cfg gapCap).haloPrimes) :
    let r:=runSuper ps base core halo limit cfg effS0 maxSteps denseOther stale order gapCap
    BinaryOn (row (listHalfGap (primeInterval (30*base) (windowH base (core+halo) limit))) (K-1)) 0 r.phase1.corePrimes := by
  have hb := runSuper_settled_at ps cover base core halo limit cfg effS0 maxSteps denseOther stale order gapCap hin hq heff ho hu K hK hmax
  have hpos : 1≤K := Nat.le_trans (runSuper_positive ps base core halo limit cfg effS0 maxSteps denseOther stale order gapCap) hK
  have hrel := phase1_halo_extent ps base core halo limit cfg gapCap K hh hpos hhalo
  dsimp only at hb ⊢
  have hext : (runSuper ps base core halo limit cfg effS0 maxSteps denseOther stale order gapCap).coreGaps+(K-1)≤
      (runSuper ps base core halo limit cfg effS0 maxSteps denseOther stale order gapCap).totalGaps := hrel.2
  have hecore : (runSuper ps base core halo limit cfg effS0 maxSteps denseOther stale order gapCap).coreGaps=
      (runSuper ps base core halo limit cfg effS0 maxSteps denseOther stale order gapCap).phase1.corePrimes := hrel.1
  simp only [Phase2Host.certifiedLength,hh,decide_true,ite_true] at hb
  rw [Nat.min_eq_left (by omega),hecore] at hb
  exact hb

/-- A final source window certifies its entire shrinking half-gap row, including
the final partial1024 block, at every global target K through4096. -/
theorem runSuper_final_settled_at (ps : List Nat) (cover base core limit : Nat) (cfg : Nat → GpuSieveExecution.Config)
    (effS0 maxSteps : Nat) (denseOther : Nat → Nat → Nat) (stale : Nat → Nat → Nat → Nat)
    (order : List Nat) (gapCap : Nat) (hin : Inputs ps cover base core 0 limit cfg)
    (hq : QueueOrder (runPhase1 ps base core 0 limit cfg gapCap) 0 effS0 order)
    (heff : effS0=256 ∨ effS0=384)
    (ho : (runSuper ps base core 0 limit cfg effS0 maxSteps denseOther stale order gapCap).overflow=0#32)
    (hu : (runSuper ps base core 0 limit cfg effS0 maxSteps denseOther stale order gapCap).unresolved=0#32)
    (K : Nat) (hK : (runSuper ps base core 0 limit cfg effS0 maxSteps denseOther stale order gapCap).phase2.K≤K)
    (hmax : K≤4096) :
    BinaryOn (row (listHalfGap (primeInterval (30*base) (windowH base core limit))) (K-1)) 0
      ((primeInterval (30*base) (windowH base core limit)).length-1-(K-1)) := by
  have hb := runSuper_settled_at ps cover base core 0 limit cfg effS0 maxSteps denseOther stale order gapCap hin hq heff ho hu K hK hmax
  have hr := runSuper_exact ps cover base core 0 limit cfg effS0 maxSteps denseOther stale order gapCap hin ho
  dsimp only at hb hr
  rcases hr with ⟨hp,hg,hcore,hhalo,htp,htf,hct,hbound⟩
  rw [hp] at htp
  simp only [Phase2Host.certifiedLength,show decide (0<(0:Nat))=false by decide,Bool.false_eq_true,ite_false,Nat.add_zero] at hb htp
  rw [htp] at hb
  exact hb


theorem runSuper_input_pair_interval (ps : List Nat) (cover base core halo limit : Nat) (cfg : Nat → GpuSieveExecution.Config)
    (effS0 maxSteps : Nat) (denseOther : Nat → Nat → Nat) (stale : Nat → Nat → Nat → Nat)
    (order : List Nat) (gapCap j : Nat) (hin : Inputs ps cover base core halo limit cfg)
    (ho : (runSuper ps base core halo limit cfg effS0 maxSteps denseOther stale order gapCap).overflow=0#32)
    (hj : j<(runSuper ps base core halo limit cfg effS0 maxSteps denseOther stale order gapCap).totalGaps) :
    input (runSuper ps base core halo limit cfg effS0 maxSteps denseOther stale order gapCap).phase1 j=
      listHalfGap (primeInterval (30*base) (windowH base (core+halo) limit)) j := by
  have hf := (source_flags ps base core halo limit cfg effS0 maxSteps denseOther stale order gapCap ho).1
  have hp := (runSuper_exact ps cover base core halo limit cfg effS0 maxSteps denseOther stale order gapCap hin ho).1
  have he := phase1_input_pair ps base core halo limit cfg gapCap j hf hj
  change input (runSuper ps base core halo limit cfg effS0 maxSteps denseOther stale order gapCap).phase1 j=
    listHalfGap (runSuper ps base core halo limit cfg effS0 maxSteps denseOther stale order gapCap).phase1.primeList j at he
  rw [hp] at he
  exact he

theorem runSuper_geometry_u32 (ps : List Nat) (base core halo limit : Nat) (cfg : Nat → GpuSieveExecution.Config)
    (effS0 maxSteps : Nat) (denseOther : Nat → Nat → Nat) (stale : Nat → Nat → Nat → Nat)
    (order : List Nat) (gapCap : Nat) (hn : core+halo≤8192)
    (hq : QueueOrder (runPhase1 ps base core halo limit cfg gapCap) halo effS0 order) :
    (runSuper ps base core halo limit cfg effS0 maxSteps denseOther stale order gapCap).totalGaps≤2^32 ∧
      order.length<2^32 := by
  have hp := (runPhase1_total_u64 ps base core halo limit cfg gapCap hn).1
  have hm := (runPhase1_metadata ps base core halo limit cfg gapCap).1
  have ht : (runPhase1 ps base core halo limit cfg gapCap).metadata.total-1≤2^32 := by omega
  exact ⟨ht,Phase2Host.order_length_no_wrap _ _ _ _ effS0 order hq ht
    (phase1_core_le_total ps base core halo limit cfg gapCap)⟩

end Gilbreath.SuperSegment
