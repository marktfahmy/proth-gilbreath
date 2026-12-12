import Gilbreath.BaseInitialization
import Gilbreath.CpuInitialization
import Gilbreath.Phase1Host
import Gilbreath.DiagnosticFields

namespace Gilbreath.InitialProgram
open Gilbreath Gilbreath.Problem Gilbreath.BaseInitialization

local notation "H" => Gilbreath.InitialGapBounds.H
local notation "S" => Gilbreath.HostCoverage.S

structure Inputs (X : Nat) where
  outer : SqrtCall (X-1)
  inner : SqrtCall (baseLimit X outer)
  interval : SqrtCall (H-1)

def intervalRoot {X : Nat} (a : Inputs X) : Nat :=
  Gilbreath.RootCorrection.correctedRoot (H-1) (initialGuess a.interval)

def primes {X : Nat} (a : Inputs X) : List Nat :=
  Gilbreath.CpuInterval.intervalOutput (basePrimes X a.outer a.inner) (intervalRoot a) 2 H

def coreCount {X : Nat} (a : Inputs X) : Nat :=
  ((primes a).takeWhile (fun p => p<S)).length

/-- Execution outputs are equations to source computations, including the base
coverage guard and both CPU verification loops. No prime or triangle truth is a field. -/
structure Executes (X : Nat) (a : Inputs X) (r : Gilbreath.Trace.Initial) : Prop where
  baseGuardPassed : baseGuard (basePrimes X a.outer a.inner) (intervalRoot a)=true
  firstColumnPassed : Cpu.verifyFirstColumn (primes a) 4096=true
  denseReturned : Cpu.denseSettlement (CpuInitialization.initialHalfGaps (primes a)) 4096=some r.kWindow
  coreCountReturned : r.corePrimes=coreCount a
  haloCountReturned : r.haloPrimes=(primes a).length-coreCount a
  firstColumnField : r.firstColumnPassed=true
  settledField : r.settled=true
  throughField : r.firstColumnThrough=4096
  haloFirstReturned : r.haloFirstP=(primes a)[coreCount a]!
  haloLastReturned : r.haloLastP=(primes a).getLast!
  coreGReturned : r.coreMaxK=DiagnosticFields.cpuCoreG
    (CpuInitialization.initialHalfGaps (primes a)) (coreCount a-1) r.kWindow
  maxGapReturned : r.maxGap=DiagnosticFields.cpuMaxGap
    (CpuInitialization.initialHalfGaps (primes a))

/-- Outer and interval corrected roots both come from literal source loops. -/
theorem primes_exact (X : Nat) (a : Inputs X) (hlo : H≤X) (hhi : X≤10^18) :
    primes a=primesBelow H := by
  have hb := baseLimit_bounds X a.outer hhi
  have hs := Gilbreath.Binary64Root.small_root_sufficient (baseLimit X a.outer)
    a.inner.input a.inner.output hb.2.1 a.inner.conversion a.inner.squareRoot
  have hir : intervalRoot a=Nat.sqrt (H-1) := Gilbreath.RootCorrection.correctedRoot_exact _ _
  have hcover : intervalRoot a≤baseLimit X a.outer := by
    have hh := Nat.sqrt_le (H-1)
    have hr : Nat.sqrt (H-1)≤Nat.sqrt (X-1) :=
      (square_bound_iff _ _).mp (Nat.le_trans hh (by omega))
    rw [hir,baseLimit,limitRoot_exact]
    omega
  have hupper : H≤(intervalRoot a+1)*(intervalRoot a+1) := by
    rw [hir]
    have hh := Nat.lt_succ_sqrt (H-1)
    simp only [Nat.succ_eq_add_one] at hh
    have hH : 0<H := by decide
    omega
  exact Gilbreath.CpuInterval.intervalOutput_initial_exact _ _ _ H (by omega)
    hs.1 hcover hupper

theorem prefix_count (L U : Nat) (h : L≤U) :
    ((primesBelow U).takeWhile (fun p => p<L)).length=primeCount L := by
  have hs := primesBelow_ordered U
  have ht : (primesBelow U).takeWhile (fun p => p<L)=
      (primesBelow U).filter (fun p => p<L) := by
    by_cases hz : L=0
    · subst L
      cases primesBelow U <;> simp [List.takeWhile,List.filter]
    · have hfn : (fun p : Nat => decide (p<L))=(fun p => decide (p≤L-1)) := by
        funext p
        simp only [decide_eq_decide]
        omega
      rw [hfn]
      exact Gilbreath.Phase1Host.takeWhile_sorted_filter _ _ hs
  rw [ht]
  have he : (primesBelow U).filter (fun p => p<L)=primesBelow L := by
    by_cases hz : L=0
    · subst L; simp [primesBelow]
    · have hf := Gilbreath.Phase1Host.filter_le_primesBelow U (L-1) (by omega)
      have hfn : (fun p : Nat => decide (p<L))=(fun p => decide (p≤L-1)) := by
        funext p
        simp only [decide_eq_decide]
        omega
      rw [hfn,hf,show L-1+1=L by omega]
  rw [he]
  rfl

theorem coreCount_exact (X : Nat) (a : Inputs X) (hlo : H≤X) (hhi : X≤10^18) :
    coreCount a=primeCount S := by
  unfold coreCount
  rw [primes_exact X a hlo hhi]
  exact prefix_count S H (by decide)

theorem length_count (U : Nat) : (primesBelow U).length=primeCount U := rfl

theorem executes_counts (X : Nat) (a : Inputs X) (r : Gilbreath.Trace.Initial)
    (hlo : H≤X) (hhi : X≤10^18) (h : Executes X a r) :
    r.corePrimes=primeCount S ∧ r.haloPrimes=primeCount H-primeCount S := by
  constructor
  · rw [h.coreCountReturned,coreCount_exact X a hlo hhi]
  · rw [h.haloCountReturned,coreCount_exact X a hlo hhi,primes_exact X a hlo hhi]
    exact congrArg (fun n => n-primeCount S) (length_count H)

theorem executes_firstColumn (X : Nat) (a : Inputs X) (r : Gilbreath.Trace.Initial)
    (hlo : H≤X) (hhi : X≤10^18) (h : Executes X a r) :
    ∀k,1≤k → k≤4096 → row (fun j=>(primesBelow X)[j]!) k 0=1 := by
  apply CpuInitialization.initialFirstCheck_global X hlo
  have hh := h.firstColumnPassed
  rw [primes_exact X a hlo hhi] at hh
  exact hh

theorem executes_settlement (X : Nat) (a : Inputs X) (r : Gilbreath.Trace.Initial)
    (hlo : H≤X) (hhi : X≤10^18) (h : Executes X a r) :
    1≤r.kWindow ∧ r.kWindow≤4097 ∧
    BinaryOn (row (halfGap (fun j=>(primesBelow H)[j]!)) (r.kWindow-1)) 0
      ((primesBelow H).length-2-(r.kWindow-1)) := by
  apply CpuInitialization.initialSettlement_sound
  have hh := h.denseReturned
  rw [primes_exact X a hlo hhi] at hh
  exact hh

end Gilbreath.InitialProgram
