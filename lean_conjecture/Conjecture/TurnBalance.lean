import Conjecture.TurnPacking

namespace Conjecture.TurnBalance
open TurnSplit TurnPairs TurnLanes TurnCertificate RecordLoss MeshContent RankObstructions

def col (s : Nat) := pathColumn h1 s
def ht (s : Nat) := value h1 s

private theorem range (s r t : Nat) (le : r≤t) :
    col s t ≤ col s r ∧ col s r+r ≤ col s t+t := by
  have z := span (flow s) (r+1) (t+1) (by omega)
  simp only [route,extend,Nat.add_sub_cancel] at z
  unfold col
  omega

def Rich (s r t : Nat) :=
  1 < ones h1 r (col s t) (t-r+1)

-- Both orientations are necessary inside every loss-free rich interval.
theorem directions {s r t : Nat} (le : r≤t) (fit : t≤s)
    (rich : Rich s r t) (flat : ht s r = ht s t) :
    OddSegmentMass.Paid h1 s r (t-r) ∧ col s t < col s r ∧ col s r+r < col s t+t := by
  let a := fun i => d h1 r (col s t+i)
  have eq (n : Nat) :
      TurnDistance.diff n a (fun _ => 0) = ones h1 r (col s t) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [TurnDistance.diff,ones,RootLyapunov.sumRange,Nat.zero_add,Nat.add_zero] at ih ⊢
      rw [ih]
  obtain ⟨i,j,l,h,oi,oj⟩ := TurnGreedyCode.two a (t-r+1) (by rw [eq]; exact rich)
  obtain ⟨pd,b,bl,bu,turn⟩ := pair_turn (s:=s) (r:=r) (t:=t) (D:=j-i) (x:=col s t+i)
    (by omega) le fit flat (by unfold col; omega) (by unfold col; omega) oi
    (by rw [Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_lt l)]; exact oj)
  have h₁ := range s r b bl
  have h₂ := range s b (b+1) (by omega)
  have h₃ := range s (b+1) (b+1+1) (by omega)
  have h₄ := range s (b+1+1) t (by omega)
  unfold dir at turn
  unfold col at *
  exact ⟨pd,by omega,by omega⟩

-- The index n counts intervals with pairwise disjoint steps.
inductive Chain (s : Nat) (a : Nat) : Nat → Nat → Prop where
  | start : Chain s a a 0
  | add {r u t n : Nat} (before : Chain s a r n) (lo : r≤u) (le : u≤t)
      (h : Rich s u t) : Chain s a t (n+1)

theorem charge {s a t n : Nat} (chain : Chain s a t n) (fit : t≤s) :
    a≤t ∧ n+ht s t+col s t ≤ ht s a+col s a ∧
    n+ht s t+col s a+a ≤ ht s a+col s t+t := by
  induction chain with
  | start => simp
  | @add r u t n before lo le rich ih =>
    obtain ⟨b,l,h⟩ := ih (by omega)
    have a₁ := range s r u lo
    have a₂ := range s u t le
    have f : ht s u≤ht s r := DivisorGrid.down h1 s r u lo (by omega)
    have g : ht s t≤ht s u := DivisorGrid.down h1 s u t le fit
    rcases Nat.eq_or_lt_of_le g with e|e
    · obtain ⟨_,x,y⟩ := directions le fit rich e.symm
      omega
    · omega

theorem budget {s a t n : Nat} (chain : Chain s a t n) (fit : t≤s) :
    n ≤ ht s a-ht s s + min (col s a) (s-a-col s a) := by
  have z := charge chain fit
  have h := range s t s fit
  have top : col s s=0 := Nat.eq_zero_of_le_zero (by
    simpa [col] using pathColumn_fit h1 s s)
  have le : ht s s≤ht s t := DivisorGrid.down h1 s t s fit (Nat.le_refl _)
  omega

theorem dyadic {s w : Nat} (many : 1<mismatches (col s (2*2^w-2)) (2^w) (2^w)) :
    Rich s (2^w-1) (2*2^w-2) := by
  have m := dyadic_mismatches (2^w-1) (col s (2*2^w-2)) (2^w) w [] rfl
  have p : 0<2^w := Nat.pow_pos (by decide)
  simp only [jumps,List.length_nil,Nat.pow_zero,Nat.one_mul,Nat.add_zero] at m
  unfold Rich
  rw [show 2*2^w-2-(2^w-1)+1=2^w by omega]
  omega

end Conjecture.TurnBalance
