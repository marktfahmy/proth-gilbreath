import Gilbreath.Phase2Host
import Gilbreath.CpuInitialization

namespace Gilbreath.DiagnosticFields
open Gilbreath
open Gilbreath.Phase2Execution

/-- Literal initial max-gap scan, using widened uint16 half gaps. -/
def cpuMaxGap (input : List Nat) : Nat := input.foldl (fun m v=>max m (2*v)) 0

structure CpuTracking where
  current : Nat → Nat
  last : Nat → Nat

/-- One source dense row scan, then its increasing-i in-place differences. -/
def cpuTrackStep (nh core step : Nat) (s : CpuTracking) : CpuTracking :=
  let last := fun i => if i<min core (nh-step) ∧ 1<s.current i then step+1 else s.last i
  ⟨Cpu.densePrefix s.current (nh-step-1),last⟩

def cpuTrack (input : List Nat) (core : Nat) : Nat → CpuTracking
  | 0 => ⟨fun i=>input[i]!,fun _=>0⟩
  | steps+1 => cpuTrackStep input.length (min core input.length) steps (cpuTrack input core steps)

/-- On the successful returned row K, source has scanned exactly K rows before
reducing last_gt1[i]+1. Empty input returns1 before allocating that vector. -/
def cpuCoreG (input : List Nat) (core K : Nat) : Nat :=
  if input.isEmpty then 1 else
    (List.range (min core input.length)).foldl
      (fun m i=>max m ((cpuTrack input core K).last i+1)) 1

/-- Core vote is the source clipped scan, independently of the all-domain vote. -/
def denseCoreAny (buffers : DenseBuffers) (core length : Nat) : Bool :=
  (List.range (min core length)).any (fun i=>decide (1<buffers.current i))

def tinyG : Nat → Nat → Nat → Nat → DenseBuffers → Nat → Nat
  | 0,_,_,_,_,g => g
  | fuel+1,length,core,step,buffers,g =>
      if length≤step then g else
      let g := if denseCoreAny buffers core (length-step) then step+2 else g
      if !denseAny buffers (length-step) then g
      else if length-step≤1 then g
      else tinyG fuel length core (step+1)
        (denseAdvance buffers (length-(step+1))) g

def sparseCoreAny (state : Phase2.SparseRow) (core length : Nat) : Bool :=
  (List.range (min core length)).any state.active

/-- Source next-row vote updates G BEFORE the any_nxt early return. -/
def sparseG : Nat → Nat → Nat → Nat → Phase2.SparseRow →
    (Nat → Nat → Nat) → Nat → Nat
  | 0,_,_,_,_,_,g => g
  | fuel+1,length,core,step,state,stale,g =>
      if length-step≤1 then g else
      let next:=wordSparseStep state (length-(step+1)) (stale step)
      let g:=if sparseCoreAny next core (length-(step+1)) then 256+step+3 else g
      if !anyActive next (length-(step+1)) then g
      else sparseG fuel length core (step+1) next stale g

/-- Exact source diagnostic, including the deliberately fixed257 return when
any256 is false and the loss of all pre256 core history. -/
def pass2BCoreG (input : Nat → Nat) (length core maxSteps : Nat)
    (denseOther : Nat → Nat) (stale : Nat → Nat → Nat) : Nat :=
  if length=0 then 1 else
  if ctaOverflow input length then 0 else
  let input:=paddedTile input length
  if length≤256 then tinyG (maxSteps+1) length core 0 ⟨input,denseOther⟩ 1 else
  let valid:=length-256
  let seed:=seedExecution input valid
  if !anyActive seed valid then 257 else
  sparseG (maxSteps-256) valid core 0 seed stale
    (if sparseCoreAny seed core valid then 258 else 257)

/-- Host max reduction uses actual queue entries; skipped blocks contribute
effS0+1 even when their exact historical core G is smaller. -/
def fastCoreG (input : Nat → Nat) (total core : Nat) (hasHalo : Bool)
    (effS0 maxSteps : Nat) (denseOther : Nat → Nat → Nat)
    (stale : Nat → Nat → Nat → Nat) (order : List Nat) : Nat :=
  if core=0 then 1 else
  order.foldl (fun g b=>max g (pass2BCoreG
    (Phase2Host.shifted input (1024*b)) (Phase2Host.tileLength total b)
    (min 1024 (core-1024*b)) maxSteps (denseOther b) (stale b)))
    (if order.length<Phase2Host.coreBlocks total core hasHalo then max 1 (effS0+1) else 1)

theorem pass2BCoreG_empty (input : Nat → Nat) (core maxSteps : Nat)
    (denseOther : Nat → Nat) (stale : Nat → Nat → Nat) :
    pass2BCoreG input 0 core maxSteps denseOther stale=1 := by simp [pass2BCoreG]

theorem pass2BCoreG_seeded_return (input : Nat → Nat) (length core maxSteps : Nat)
    (denseOther : Nat → Nat) (stale : Nat → Nat → Nat)
    (hlen : 256<length) (hov : ctaOverflow input length=false)
    (hseed : anyActive (seedExecution (paddedTile input length) (length-256)) (length-256)=false) :
    pass2BCoreG input length core maxSteps denseOther stale=257 := by
  simp [pass2BCoreG,show length≠0 by omega,show ¬length≤256 by omega,hov,hseed]

/-- Tracking uses exactly the source increasing-i dense update, not an oracle row. -/
theorem cpuTrack_current (input : List Nat) (core steps i : Nat)
    (hi : i+steps<input.length) :
    (cpuTrack input core steps).current i=row (fun j=>input[j]!) steps i := by
  induction steps generalizing i with
  | zero => rfl
  | succ steps ih =>
    change Cpu.densePrefix (cpuTrack input core steps).current
      (input.length-steps-1) i = _
    rw [Cpu.densePrefix_exact,ite_eq_left (show i<input.length-steps-1 by omega)]
    rw [ih i (by omega),ih (i+1) (by omega)]
    rfl

theorem cpuTrack_last_bound (input : List Nat) (core steps i : Nat) :
    (cpuTrack input core steps).last i≤steps := by
  induction steps with
  | zero => simp [cpuTrack]
  | succ steps ih =>
    change (if i<min (min core input.length) (input.length-steps) ∧
      1<(cpuTrack input core steps).current i then steps+1 else
      (cpuTrack input core steps).last i) ≤ steps+1
    split <;> omega

/-- The emitted last_gt1 update corresponds to the actual row and clipped core. -/
theorem cpuTrack_last_update (input : List Nat) (core step i : Nat)
    (hi : i+step<input.length) :
    (cpuTrack input core (step+1)).last i=
      if i<min core input.length ∧ 1<row (fun j=>input[j]!) step i
      then step+1 else (cpuTrack input core step).last i := by
  change (if i<min (min core input.length) (input.length-step) ∧
    1<(cpuTrack input core step).current i then step+1 else _) = _
  rw [cpuTrack_current input core step i hi]
  have he : (i<min (min core input.length) (input.length-step)) ↔
      i<min core input.length := by omega
  simp only [he]

theorem fastCoreG_permutation (input : Nat → Nat) (total core : Nat) (hasHalo : Bool)
    (effS0 maxSteps : Nat) (denseOther : Nat → Nat → Nat)
    (stale : Nat → Nat → Nat → Nat) (a b : List Nat) (hp : a.Perm b) :
    fastCoreG input total core hasHalo effS0 maxSteps denseOther stale a=
      fastCoreG input total core hasHalo effS0 maxSteps denseOther stale b := by
  unfold fastCoreG
  rw [hp.length_eq]
  split
  · rfl
  · apply hp.foldl_eq'
    intro x hx y hy z
    omega

end Gilbreath.DiagnosticFields
