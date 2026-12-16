import Conjecture.TurnCertificate

namespace Conjecture.TurnPairs
open ExploreNewton TurnSplit RootLyapunov

def obs (a q : Nat → Nat) (t : Nat) := bit a t (q t)

def hit (a q : Nat → Nat) (t : Nat) :=
  if obs a q t = 1 ∧ (obs a q (t+1) = 0 ∨
    (obs a q (t+2) = 1 ∧ q t+q (t+2) ≠ 2*q (t+1))) then 1 else 0

def bank (a q : Nat → Nat) (t : Nat) :=
  obs a q t + obs a q (t+1) + 2*(obs a q t - obs a q (t+1))

theorem charge (a q : Nat → Nat) (t : Nat) :
    event a q t + bank a q t ≤ 4*hit a q t + bank a q (t+1) := by
  unfold bank obs bit event hit
  unfold obs bit
  dsimp only
  rw [show t+1+1=t+2 by omega]
  split <;> split <;> omega

theorem paid (a q : Nat → Nat) (n : Nat) :
    bendWork a q (n+1) ≤ 4*sumRange (hit a q) 0 n + 3 := by
  have e (k : Nat) : bendWork a q (k+1) ≤ 4*sumRange (hit a q) 0 k + bank a q k := by
    induction k with
    | zero => simp [bendWork,sumRange]
    | succ k ih =>
      have := charge a q k
      rw [bendWork,sumRange,Nat.zero_add]
      omega
  have := e n
  unfold bank obs bit at this
  omega

theorem adjacent (a q : Nat → Nat) (t : Nat)
    (mv : ∀ i, t≤i → i<t+2 → q (i+1)≤q i ∧ q i≤q (i+1)+1)
    (yes : 0 < hit a q t) :
    ∃ j, q (t+2) ≤ j ∧ j≤q (t+2)+1 ∧ bit a t j=1 ∧ bit a t (j+1)=1 := by
  have x := mv t (by omega) (by omega)
  have y := mv (t+1) (by omega) (by omega)
  let l := q (t+2)
  have h : bit a t (q t) = 1 ∧ (bit a (t+1) (q (t+1)) = 0 ∨
      (bit a (t+2) l = 1 ∧ q t+l ≠ 2*q (t+1))) := by
    unfold hit at yes
    split at yes
    · assumption
    · omega
  have rule (i j : Nat) : bit a (i+1) j = (bit a i j + bit a i (j+1))%2 :=
    absDiff_bit _ _
  have cap (i : Nat) : bit a t i ≤ 1 := by unfold bit; omega
  rcases h.2 with z|z
  · refine ⟨q (t+1),y.1,y.2,?_⟩
    rw [rule] at z
    have := cap (q (t+1))
    have := cap (q (t+1)+1)
    rcases show q t=q (t+1) ∨ q t=q (t+1)+1 by omega with e|e <;>
      have w := h.1 <;> rw [e] at w <;> omega
  · have m := h.1
    have first := z.1
    rw [rule,rule,rule] at first
    change l ≤ q (t+1) ∧ q (t+1) ≤ l+1 at y
    have left := cap l
    have middle := cap (l+1)
    have right := cap (l+2)
    rw [show q t=l+1 by omega] at m
    by_cases side : bit a t l=1
    · exact ⟨l,by omega,by omega,side,m⟩
    · exact ⟨l+1,by omega,by omega,m,by change bit a t (l+2)=1; rw [show l+1+1=l+2 by omega] at first; omega⟩

def sample (a : Nat → Nat) (D u i : Nat) := a (u+i*D)

theorem lift (a : Nat → Nat) (w u k i : Nat) :
    bit (sample a (2^w) u) k i = bit a (k*2^w) (u+i*2^w) := by
  induction k generalizing i with
  | zero => simp [bit,sample,d]
  | succ k ih =>
    have e : bit (sample a (2^w) u) (k+1) i =
        (bit (sample a (2^w) u) k i + bit (sample a (2^w) u) k (i+1))%2 :=
      absDiff_bit _ _
    rw [e,ih,ih,Nat.succ_mul,Nat.succ_mul,← Nat.add_assoc]
    exact (frobenius_jump a w (k*2^w) (u+i*2^w)).symm

-- One representative of each residue class in the D-point interval
-- ending a packet of D fine rows.
def track (p : Nat → Nat) (D u k : Nat) :=
  (p ((k+1)*D-1)+D-1-u)/D

theorem window (p : Nat → Nat) (D u k : Nat) (hu : u<D) :
    p ((k+1)*D-1) ≤ u+track p D u k * D ∧
    u+track p D u k * D < p ((k+1)*D-1)+D := by
  have e := Nat.mod_add_div (p ((k+1)*D-1)+D-1-u) D
  have := Nat.mod_lt (p ((k+1)*D-1)+D-1-u) (show 0<D by omega)
  unfold track
  rw [Nat.mul_comm D] at e
  omega

def Flow (p : Nat → Nat) : Prop := ∀ i, p (i+1) ≤ p i ∧ p i ≤ p (i+1)+1

theorem span {p : Nat → Nat} (flow : Flow p) (i j : Nat) (le : i≤j) :
    p j≤p i ∧ p i+i ≤ p j+j := by
  induction le with
  | refl => omega
  | @step j h ih =>
    have := flow j
    change p (j+1)≤p i ∧ p i+i ≤ p (j+1)+(j+1)
    omega

theorem flow_track {p : Nat → Nat} (flow : Flow p) (D u : Nat) (hu : u<D) :
    Flow (track p D u) := by
  intro i
  have lo := window p D u i hu
  have hi := window p D u (i+1) hu
  have e := span flow ((i+1)*D-1) ((i+1+1)*D-1) (by rw [Nat.succ_mul (i+1)]; omega)
  rw [Nat.succ_mul (i+1)] at e hi
  constructor
  · apply Nat.le_of_not_gt
    intro h
    have := Nat.mul_le_mul_right D (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at this
    omega
  · apply Nat.le_of_not_gt
    intro h
    have := Nat.mul_le_mul_right D h
    rw [Nat.succ_mul,Nat.succ_mul] at this
    omega

end Conjecture.TurnPairs
