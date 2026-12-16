import Conjecture.TurnPairs
import Conjecture.BendWindows

namespace Conjecture.TurnLanes
open ExploreNewton TurnSplit TurnPairs TurnCertificate RecordLoss MeshContent GreedyFootprint

def route (s : Nat) := extend (pathColumn h1 s)
def lane (s D u : Nat) := track (route s) D u
def word (D u : Nat) := sample primeColor D u

theorem flow (s : Nat) : Flow (route s) := by
  intro i
  by_cases le : i<s+1
  · exact (extendsPath (actual h1 s)).2 i le
  · have := pathColumn_fit h1 s (i-1)
    have := pathColumn_fit h1 s (i+1-1)
    unfold route extend
    omega

theorem sampled {s D u j : Nat} (hu : u<D) (last : s+2≤(j+1)*D) :
    Moves (lane s D u) j := by
  have h := window (route s) D u j hu
  have top : route s ((j+1)*D-1)=0 := by
    have := pathColumn_fit h1 s ((j+1)*D-1-1)
    unfold route extend
    omega
  rw [top] at h
  refine ⟨?_,fun i _ => flow_track (flow s) D u hu i⟩
  apply Nat.eq_zero_of_le_zero
  apply Nat.le_of_not_gt
  intro h₀
  have : D ≤ track (route s) D u j * D := Nat.le_mul_of_pos_left D h₀
  omega

def first (D k : Nat) := k*D-1
def last (D k : Nat) := (k+3)*D-2

theorem length (D k : Nat) (hd : 0<D) (hk : 0<k) :
    last D k = first D k + (3*D-1) := by
  have := Nat.mul_pos hk hd
  unfold last first
  rw [Nat.add_mul]
  omega

theorem color (r i : Nat) (pos : 0<r) :
    bit h1 (r-1) i = bit primeColor r i := by
  have c := halfRow_color (r-1) i
  rw [bitRow_exact,Nat.sub_add_cancel pos] at c
  exact c

theorem pair {s w u k : Nat} (hu : u<2^w) (hk : 0<k)
    (paid : 0 < hit (word (2^w) u) (lane s (2^w) u) k) :
    let D := 2^w
    let l := pathColumn h1 s (last D k)
    ∃ x, x%D=u ∧ l≤x ∧ x+D<l+3*D ∧
      bit h1 (first D k) x=1 ∧ bit h1 (first D k) (x+D)=1 := by
  let D := 2^w
  let q := lane s D u
  let l := pathColumn h1 s (last D k)
  obtain ⟨j,lo,hi,a,b⟩ := adjacent (word D u) q k
    (fun i _ _ => flow_track (flow s) D u hu i) paid
  have edge : l ≤ u+q (k+2)*D ∧ u+q (k+2)*D < l+D := by
    have h := window (route s) D u (k+2) hu
    unfold route extend at h
    rw [show (k+2+1)*D-1-1=(k+3)*D-2 by rfl] at h
    exact h
  have e := Nat.mul_le_mul_right D hi
  rw [Nat.succ_mul] at e
  have f := Nat.mul_le_mul_right D lo
  have pos : 0<k*D := Nat.mul_pos hk (by omega)
  have spec (t : Nat) :
      bit (word D u) k t = bit h1 (first D k) (u+t*D) :=
    (lift primeColor w u k t).trans (color (k*D) (u+t*D) pos).symm
  rw [spec] at a b
  rw [Nat.succ_mul,← Nat.add_assoc] at b
  change ∃ x, x%D=u ∧ l≤x ∧ x+D<l+3*D ∧ _ ∧ _
  refine ⟨u+j*D,?_,by omega,by omega,a,b⟩
  rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hu]

-- Divisibility follows on the entire base. Two odd sites force a
-- direction change strictly within the slab.
theorem pair_turn {s r t x D : Nat} (hd : 0<D) (rt : r≤t) (fit : t≤s)
    (eq : value h1 s r=value h1 s t)
    (lo : pathColumn h1 s t ≤ x) (hi : x+D≤pathColumn h1 s t+(t-r))
    (a : bit h1 r x=1) (b : bit h1 r (x+D)=1) :
    OddSegmentMass.Paid h1 s r (t-r) ∧
    ∃ i, r≤i ∧ i+1<t ∧ dir (pathColumn h1 s) i ≠ dir (pathColumn h1 s) (i+1) := by
  let p := pathColumn h1 s
  have paid : OddSegmentMass.Paid h1 s r (t-r) := by
    apply OddSegmentMass.paid_of_equal _ _ _ _ (by omega)
    · rw [Nat.add_sub_of_le rt]
      have := contains (bit h1 r) (p t) (t-r+1) x lo (by unfold p; omega)
      exact Nat.lt_of_lt_of_le (by omega : 0<bit h1 r x) this
    · rw [Nat.add_sub_of_le rt]
      exact eq.symm
  refine ⟨paid,?_⟩
  apply Classical.byContradiction
  intro no
  have flat (i : Nat) (l : r≤i) (h : i≤t) : d h1 i (p i)=value h1 s r := by
    have u := DivisorGrid.down h1 s r i l (by omega)
    have v := DivisorGrid.down h1 s i t h fit
    change value h1 s i = _
    omega
  let f := extend p
  have mv : Moves f (s+1) := extendsPath (actual h1 s)
  -- Disregard the external direction at the first step by replacing it.
  let q := fun i => if i=r then p r + dir p r else f i
  have step (i : Nat) (l : r≤i) (h : i<t) : q i=p i+dir p i := by
    unfold q
    split
    · next e => rw [e]
    · have same : dir p (i-1) = dir p i := by
        apply Classical.byContradiction
        intro e
        exact no ⟨i-1,by omega,by omega,by rwa [Nat.sub_add_cancel (show 1≤i by omega)]⟩
      have := (actual h1 s).2 (i-1) (by omega)
      rw [Nat.sub_add_cancel (show 1≤i by omega)] at this
      unfold f extend
      change p i ≤ p (i-1) ∧ p (i-1) ≤ p i+1 at this
      unfold dir at *
      rw [Nat.sub_add_cancel (show 1≤i by omega)] at same
      omega
  have past (i : Nat) (l : r≤i) : q (i+1)=p i := by simp [q,f,extend,show i+1≠r by omega]
  have quiet (i : Nat) (l : r≤i) (h : i<t) : event primeColor q i=0 := by
    have same := step i l h
    have p₁ := past i l
    have p₂ := past (i+1) (by omega)
    have e : p (i+1) ≤ p i ∧ p i ≤ p (i+1)+1 := (actual h1 s).2 i (by omega)
    have one := color (i+1) (p i) (by omega)
    have two := color (i+2) (p (i+1)) (by omega)
    rw [show i+2-1=i+1 by omega] at two
    simp only [Nat.add_sub_cancel,bit,flat i l (by omega),flat (i+1) (by omega) h] at one two
    unfold event
    rw [p₁,p₂]
    dsimp only
    unfold dir at same
    rw [ite_eq_left (by omega)]
  have mv' (i) (l : r≤i) (h : i≤t) : q (i+1)≤q i ∧ q i≤q (i+1)+1 := by
    rw [past _ l]
    unfold q
    split
    · next e =>
      have := (actual h1 s).2 r (by omega)
      unfold dir p
      rw [e]
      omega
    · have e := mv.2 i (by omega)
      have e₁ : f (i+1)=p i := rfl
      omega
  have z := BendWindows.quiet primeColor q r (t-r) (fun i l h => mv' i l (by omega))
    (fun i l h => quiet i l (by omega))
  rw [Nat.add_sub_of_le rt,past _ rt,past _ (Nat.le_refl _)] at z
  have one := color (r+1) x (by omega)
  have two := color (r+1) (x+D) (by omega)
  rw [Nat.add_sub_cancel,a] at one
  rw [Nat.add_sub_cancel,b] at two
  unfold bit at one two
  have f₁ := z.2.2.2 x lo (by unfold p; omega)
  have f₂ := z.2.2.2 (x+D) (by unfold p; omega) hi
  omega

end Conjecture.TurnLanes
