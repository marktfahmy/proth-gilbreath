import Gilbreath.Binary64Root
import Gilbreath.RootCorrection
import Gilbreath.CpuInterval

namespace Gilbreath.BaseInitialization
open Gilbreath.Problem Gilbreath.Binary64Root Gilbreath.RootCorrection

/-- The input and sqrt raw binary64 results are execution inputs satisfying
IEEE rounding contracts, not arbitrary guesses whose quality is assumed. -/
structure SqrtCall (n : Nat) where
  input : Nat
  output : Nat
  conversion : IntegerRounded n input
  squareRoot : SqrtRounded input output

def initialGuess {n : Nat} (call : SqrtCall n) : Nat := castUnsigned call.output

def limitRoot (X : Nat) (call : SqrtCall (X-1)) : Nat := correctedRoot (X-1) (initialGuess call)
def baseLimit (X : Nat) (call : SqrtCall (X-1)) : Nat := limitRoot X call+4096

theorem limitRoot_exact (X : Nat) (call : SqrtCall (X-1)) :
    limitRoot X call=Nat.sqrt (X-1) := correctedRoot_exact _ _

theorem correction_word_bounds (n : Nat) (call : SqrtCall n) (hn : n ≤ 10^18) :
    initialGuess call ≤ 2^30 ∧ raiseRoot n (initialGuess call) ≤ 2^30 ∧
    ∀ state, state ≤ raiseRoot n (initialGuess call) →
      state*state < 2^64 ∧ (state+1)*(state+1) < 2^64 := by
  have hg := sqrt_cast_bound n call.input call.output hn call.conversion call.squareRoot
  change initialGuess call ≤ 2^30 at hg
  have hr := raiseRoot_bound n (initialGuess call)
  have hs : Nat.sqrt n ≤ 10^9 := by
    simpa only [correctedRoot_exact] using correctedRoot_limit n (initialGuess call) hn
  have hb : raiseRoot n (initialGuess call) ≤ 2^30 := by omega
  refine ⟨hg,hb,?_⟩
  intro state hstate
  have hstate' : state ≤ 1073741824 := by omega
  have hmul := Nat.mul_le_mul hstate' hstate'
  have hmul' := Nat.mul_le_mul (show state+1 ≤ 1073741825 by omega)
    (show state+1 ≤ 1073741825 by omega)
  omega

theorem baseLimit_bounds (X : Nat) (call : SqrtCall (X-1)) (hX : X ≤ 10^18) :
    4096 ≤ baseLimit X call ∧ baseLimit X call ≤ 1000004096 ∧ baseLimit X call < 2^32 := by
  have h := correctedRoot_limit (X-1) (initialGuess call) (by omega)
  change limitRoot X call ≤ 10^9 at h
  unfold baseLimit
  omega

/-- Literal uncorrected small root in common.h: cast(sqrt(limit))+1. -/
def smallRoot {B : Nat} (call : SqrtCall B) : Nat := initialGuess call+1

def basePrimes (X : Nat) (outer : SqrtCall (X-1))
    (inner : SqrtCall (baseLimit X outer)) : List Nat :=
  Gilbreath.BaseSieve.generate (smallRoot inner) (baseLimit X outer)

theorem basePrimes_exact (X : Nat) (outer : SqrtCall (X-1))
    (inner : SqrtCall (baseLimit X outer)) (hX : X ≤ 10^18) :
    basePrimes X outer inner = primesBelow (baseLimit X outer+1) := by
  have hb := baseLimit_bounds X outer hX
  have hs := small_root_sufficient (baseLimit X outer) inner.input inner.output hb.2.1
    inner.conversion inner.squareRoot
  exact Gilbreath.BaseSieve.generate_eq_primesBelow _ _ hs.1

/-- This is the executable source guard, not a number-theoretic prime-gap assumption. -/
def baseGuard (base : List Nat) (root : Nat) : Bool :=
  !base.isEmpty && root ≤ base.getLast!

theorem guarded_base_coverage (base : List Nat) (B root : Nat)
    (he : base=primesBelow (B+1)) (hg : baseGuard base root=true) : root ≤ B := by
  simp only [baseGuard,Bool.and_eq_true,decide_eq_true_eq] at hg
  have hn : base ≠ [] := by
    intro h
    simp [h] at hg
  have hm : base.getLast! ∈ base := by
    simpa only [List.getLast!_eq_getLast?_getD,List.getLast?_eq_some_getLast hn,Option.getD_some]
      using List.getLast_mem hn
  rw [he] at hm
  have hb := (mem_primesBelow (B+1) _).mp hm
  rw [←he] at hb
  omega

/-- The source guard itself establishes the needed prime in the padded range
on every successful use. No unproved universal prime-gap claim is required. -/
theorem guarded_prime_witness (base : List Nat) (root padding : Nat)
    (he : base=primesBelow (root+padding+1)) (hg : baseGuard base root=true) :
    ∃ p,Prime p ∧ root≤p ∧ p≤root+padding := by
  have hguards := hg
  simp only [baseGuard,Bool.and_eq_true,decide_eq_true_eq] at hguards
  have hn : base≠[] := by intro h; simp [h] at hguards
  have hm : base.getLast!∈base := by
    simpa only [List.getLast!_eq_getLast?_getD,List.getLast?_eq_some_getLast hn,Option.getD_some]
      using List.getLast_mem hn
  rw [he] at hm
  have hp := (mem_primesBelow (root+padding+1) _).mp hm
  rw [←he] at hp
  exact ⟨base.getLast!,hp.2,hguards.2,by omega⟩

end Gilbreath.BaseInitialization
