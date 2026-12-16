import Conjecture.TurnBudget

namespace Conjecture.TurnProjection
open TurnSplit TurnPairs TurnLanes TurnBudget MeshContent RecordLoss TurnCertificate

-- A pair in the actual divisible base. The phase is the same at both sites.
def PairAt (s D u k : Nat) : Prop :=
  let r := first D k
  let t := last D k
  let l := pathColumn h1 s t
  0<k ∧ t≤s ∧ OddSegmentMass.Paid h1 s r (t-r) ∧
  (∃ x, x%D=u ∧ l≤x ∧ x+D≤l+(t-r) ∧ bit h1 r x=1 ∧ bit h1 r (x+D)=1) ∧
  ∃ i, r≤i ∧ i+1<t ∧ dir (pathColumn h1 s) i ≠ dir (pathColumn h1 s) (i+1)

theorem extract {s w u P k : Nat} (hu : u<2^w)
    (yes : 0<good s (2^w) u P k) : PairAt s (2^w) u k := by
  unfold good at yes
  split at yes
  · rename_i cond
    obtain ⟨x,res,lo,hi,a,b⟩ := pair hu cond.2.1 yes
    have hd : 0<2^w := by omega
    have e := TurnLanes.length _ _ hd cond.2.1
    obtain ⟨pd,bend⟩ := pair_turn hd (by omega) cond.2.2.1 cond.2.2.2 lo (by omega) a b
    exact ⟨cond.2.1,cond.2.2.1,pd,⟨x,res,lo,by omega,a,b⟩,bend⟩
  · omega

-- A high odd site projects to each earlier aligned row without changing phase.
theorem descend (a : Nat → Nat) (w r n x : Nat)
    (odd : bit a (r+n*2^w) x=1) :
    ∃ y, y%2^w=x%2^w ∧ x≤y ∧ y≤x+n*2^w ∧ bit a r y=1 := by
  induction n generalizing x with
  | zero => exact ⟨x,rfl,Nat.le_refl _,by simp,by simpa using odd⟩
  | succ n ih =>
    rw [Nat.succ_mul,← Nat.add_assoc] at odd
    unfold bit at odd
    rw [frobenius_jump] at odd
    rw [Nat.succ_mul]
    by_cases e : bit a (r+n*2^w) x=1
    · obtain ⟨y,r',l,h,b⟩ := ih _ e
      exact ⟨y,r',l,by omega,b⟩
    · unfold bit at e
      obtain ⟨y,r',l,h,b⟩ := ih (x+2^w) (by unfold bit; omega)
      rw [Nat.add_mod_right] at r'
      exact ⟨y,r',by omega,by omega,b⟩

-- The location may move inside the whole cone. At the given earlier
-- aligned row both a parity change and a common integer divisor survive.
def Transition (s D u r t : Nat) :=
  let l := pathColumn h1 s t
  let h := value h1 s r
  ∃ y, y%D=u ∧ l≤y ∧ y+D≤l+(t-r) ∧
    h ∣ d h1 r y ∧ h ∣ d h1 r (y+D) ∧
    bit h1 r y ≠ bit h1 r (y+D)

theorem earlier {s w u k r t m : Nat} (wit : PairAt s (2^w) u k)
    (start : first (2^w) k = r+(m+1)*2^w)
    (stop : last (2^w) k ≤ t) (fit : t≤s)
    (flat : value h1 s r = value h1 s t) :
    OddSegmentMass.Paid h1 s r (t-r) ∧ Transition s (2^w) u r t := by
  obtain ⟨hk,_,_,⟨x,res,a,b,f,_⟩,_⟩ := wit
  have hd : 0<2^w := Nat.pow_pos (by decide)
  have same := TurnLanes.length _ _ hd hk
  have rt : r≤t := by omega
  have loc := span (flow s) (last (2^w) k+1) (t+1) (by omega)
  simp only [route,extend,Nat.add_sub_cancel] at loc
  rw [start, Nat.succ_mul, Nat.add_comm (m*2^w), ← Nat.add_assoc] at f
  obtain ⟨y,res',l,h,odd⟩ := descend _ w (r+2^w) m x f
  have diff : bit h1 r y ≠ bit h1 r (y+2^w) := by
    unfold bit at *
    rw [frobenius_jump] at odd
    omega
  rw [Nat.succ_mul] at start
  let j := pathColumn h1 s t
  have ll : j ≤ y := by unfold j; omega
  have hh : y+2^w≤j+(t-r) := by unfold j; omega
  have pd : OddSegmentMass.Paid h1 s r (t-r) := by
    apply OddSegmentMass.paid_of_equal _ _ _ _ (by omega)
    · rw [Nat.add_sub_of_le rt]
      have left := contains (bit h1 r) j (t-r+1) y ll (by omega)
      have right := contains (bit h1 r) j (t-r+1) (y+2^w) (by omega) (by omega)
      change 0 < RootLyapunov.sumRange (bit h1 r) j (t-r+1)
      omega
    · rw [Nat.add_sub_of_le rt]
      exact flat.symm
  have dvd := pd.2.2.1
  rw [Nat.add_sub_of_le rt] at dvd
  exact ⟨pd,y,res'.trans res,ll,hh,dvd y ll (by unfold j at *; omega),
      dvd (y+2^w) (by unfold j at *; omega) hh,diff⟩

-- Any r-to-t segment that has a later pair in this phase must have
-- an odd multiple of its own height as a stride-D derivative.
theorem amplitude {s D u r t : Nat} (h : Transition s D u r t) :
    ∃ y, y%D=u ∧ pathColumn h1 s t≤y ∧ y+D≤pathColumn h1 s t+(t-r) ∧
      value h1 s r ≤ absDiff (d h1 r y) (d h1 r (y+D)) := by
  obtain ⟨y,e,l,h,a,b,c⟩ := h
  refine ⟨y,e,l,h,Nat.le_of_dvd ?_ ?_⟩
  · unfold bit at c
    unfold absDiff
    omega
  · unfold absDiff
    exact Nat.dvd_add (Nat.dvd_sub a b) (Nat.dvd_sub b a)

end Conjecture.TurnProjection
