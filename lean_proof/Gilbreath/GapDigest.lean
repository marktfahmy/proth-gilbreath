import Std

namespace Gilbreath.GapDigest

/-- Exact wrapping uint64 mixer from common.h. It is a diagnostic hash, never
an authentication primitive or a substitute for execution provenance. -/
def splitmix64 (input : BitVec 64) : BitVec 64 :=
  let x:=input+0x9e3779b97f4a7c15#64
  let x:=(x ^^^ (x >>> 30))*0xbf58476d1ce4e5b9#64
  let x:=(x ^^^ (x >>> 27))*0x94d049bb133111eb#64
  x ^^^ (x >>> 31)

def entry (input : Nat → Nat) (i : Nat) : BitVec 64 :=
  splitmix64 ((BitVec.ofNat 64 i <<< 16) ^^^ BitVec.ofNat 64 (input i % 65536))

/-- The four scalar additions obtained from one aligned uint2 load. -/
def vectorAdd (input : Nat → Nat) (v : Nat) (acc : BitVec 64) : BitVec 64 :=
  acc+entry input (4*v)+entry input (4*v+1)+entry input (4*v+2)+entry input (4*v+3)

def vectorLoop (input : Nat → Nat) (n4 : Nat) : Nat → Nat → BitVec 64 → BitVec 64
  | 0,_,acc => acc
  | fuel+1,v,acc => if v<n4 then vectorLoop input n4 fuel (v+65536) (vectorAdd input v acc) else acc

def threadAccumulator (input : Nat → Nat) (n tid : Nat) : BitVec 64 :=
  let n4:=n/4
  let acc:=vectorLoop input n4 (n4+1) tid 0#64
  let tail:=4*n4+tid
  if tail<n then acc+entry input tail else acc

/-- Shuffle-down leaves out-of-range lanes unspecified by the mathematical
claim; the literal self return is selected here. Lane zero's reduction uses
only in-range source lanes at every dependency. -/
def warpStep (off : Nat) (a : Nat → BitVec 64) : Nat → BitVec 64 :=
  fun lane=>a lane+a (if lane+off<32 then lane+off else lane)

def warpAccumulator (input : Nat → Nat) (n warp : Nat) : BitVec 64 :=
  let a:=fun lane=>threadAccumulator input n (32*warp+lane)
  let a:=warpStep 16 a
  let a:=warpStep 8 a
  let a:=warpStep 4 a
  let a:=warpStep 2 a
  let a:=warpStep 1 a
  a 0

/-- The 256-by-256 launch has 2048 warp leaders, each doing atomicAdd.
All additions intentionally wrap, exactly as uint64_t in the source. -/
def kernel (input : Nat → Nat) (n : Nat) : BitVec 64 :=
  (List.range 2048).foldl (fun acc warp=>acc+warpAccumulator input n warp) 0#64

def buffer (gaps : List Nat) (core : Nat) : Nat :=
  (if core=0 then 0#64 else kernel (fun i=>gaps[i]!) core).toNat

theorem buffer_word_bound (gaps : List Nat) (core : Nat) : buffer gaps core<2^64 := by
  unfold buffer
  exact BitVec.isLt _

theorem vector_indices (v n : Nat) (h : v<n/4) :
    4*v<n ∧ 4*v+1<n ∧ 4*v+2<n ∧ 4*v+3<n := by omega

theorem scalar_tail (n tid : Nat) (h : 4*(n/4)+tid<n) : tid<3 := by omega

/-- Once the monotone vector cursor has enough fuel to reach the guard,
additional fuel cannot affect the result. This justifies n4+1. -/
theorem vectorLoop_stable (input : Nat → Nat) (n4 fuel v extra : Nat)
    (acc : BitVec 64) (h : n4≤v+fuel) :
    vectorLoop input n4 (fuel+extra) v acc=vectorLoop input n4 fuel v acc := by
  induction fuel generalizing v acc with
  | zero =>
    have hv : ¬v<n4 := by omega
    cases extra <;> simp [vectorLoop,hv]
  | succ fuel ih =>
    rw [show fuel+1+extra=(fuel+extra)+1 by omega]
    simp only [vectorLoop]
    split
    · exact ih (v+65536) (vectorAdd input v acc) (by omega)
    · rfl

theorem vectorLoop_default_sufficient (input : Nat → Nat) (n4 v extra : Nat)
    (acc : BitVec 64) :
    vectorLoop input n4 (n4+1+extra) v acc=vectorLoop input n4 (n4+1) v acc :=
  vectorLoop_stable input n4 (n4+1) v extra acc (by omega)

/-- Dependency order of the source five shuffle-down stages at lane0. -/
def leaderIndices : List Nat :=
  [0,16,8,24,4,20,12,28,2,18,10,26,6,22,14,30,
   1,17,9,25,5,21,13,29,3,19,11,27,7,23,15,31]

theorem leaderIndices_permutation : leaderIndices.Perm (List.range 32) := by decide

def warpReduce (a : Nat → BitVec 64) : BitVec 64 :=
  (warpStep 1 (warpStep 2 (warpStep 4 (warpStep 8 (warpStep 16 a))))) 0

theorem warpReduce_sum (a : Nat → BitVec 64) :
    warpReduce a=leaderIndices.foldl (fun acc lane=>acc+a lane) 0#64 := by
  simp [warpReduce,warpStep,leaderIndices,BitVec.add_assoc]

/-- An arbitrary out-of-range shuffle payload cannot enter lane0's cone. -/
def warpStepWith (off : Nat) (outside a : Nat → BitVec 64) : Nat → BitVec 64 :=
  fun lane=>a lane+(if lane+off<32 then a (lane+off) else outside lane)

theorem warpReduce_outside_independent (a : Nat → BitVec 64)
    (outside : Nat → Nat → BitVec 64) :
    (warpStepWith 1 (outside 1)
      (warpStepWith 2 (outside 2)
        (warpStepWith 4 (outside 4)
          (warpStepWith 8 (outside 8) (warpStepWith 16 (outside 16) a))))) 0=warpReduce a := by
  simp [warpStepWith,warpReduce,warpStep]

theorem wrapping_sum_permutation (f : Nat → BitVec 64) (a b : List Nat)
    (hp : a.Perm b) (initial : BitVec 64) :
    a.foldl (fun acc i=>acc+f i) initial=b.foldl (fun acc i=>acc+f i) initial := by
  apply hp.foldl_eq'
  intro x hx y hy acc
  rw [BitVec.add_assoc,BitVec.add_assoc,BitVec.add_comm (f x) (f y)]

theorem warpReduce_ordered (a : Nat → BitVec 64) :
    warpReduce a=(List.range 32).foldl (fun acc lane=>acc+a lane) 0#64 := by
  rw [warpReduce_sum]
  exact wrapping_sum_permutation a _ _ leaderIndices_permutation _

/-- Any atomic linearization of all2048 leader additions gives this same hash. -/
theorem kernel_atomic_order (input : Nat → Nat) (n : Nat) (order : List Nat)
    (hp : order.Perm (List.range 2048)) :
    order.foldl (fun acc warp=>acc+warpAccumulator input n warp) 0#64=kernel input n :=
  wrapping_sum_permutation _ _ _ hp _

/-- Cursor component of the literal guarded vector loop. -/
def vectorCursor (n4 : Nat) : Nat → Nat → Nat
  | 0,v=>v
  | fuel+1,v=>if v<n4 then vectorCursor n4 fuel (v+65536) else v

theorem vectorCursor_terminal (n4 fuel v : Nat) (h : n4≤v+fuel) :
    n4≤vectorCursor n4 fuel v := by
  induction fuel generalizing v with
  | zero => simpa [vectorCursor] using h
  | succ fuel ih =>
    simp only [vectorCursor]
    split
    · exact ih (v+65536) (by omega)
    · omega

theorem vectorLoop_default_exhausts_guard (n4 v : Nat) :
    ¬vectorCursor n4 (n4+1) v<n4 := by
  have h := vectorCursor_terminal n4 (n4+1) v (by omega)
  omega

/-- Literal warp accumulator is exactly the wrapping sum of its32 lanes. -/
theorem warpAccumulator_lanes (input : Nat → Nat) (n warp : Nat) :
    warpAccumulator input n warp=(List.range 32).foldl
      (fun acc lane=>acc+threadAccumulator input n (32*warp+lane)) 0#64 :=
  warpReduce_ordered _

end Gilbreath.GapDigest
