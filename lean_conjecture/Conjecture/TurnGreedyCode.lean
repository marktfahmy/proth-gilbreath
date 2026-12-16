import Conjecture.TurnCode

namespace Conjecture.TurnGreedyCode
open TurnSpan TurnMatrix TurnAtlas TurnDistance TurnLanes TurnSplit
open ExploreNewton RecordLoss RootLyapunov MeshContent

theorem two (V : Vec) (B : Nat) (big : 1<diff B V (fun _ => 0)) :
    ∃ i j, i<j ∧ j<B ∧ V i%2=1 ∧ V j%2=1 := by
  have one (n : Nat) (pos : 0<diff n V (fun _ => 0)) :
      ∃ i, i<n ∧ V i%2=1 := by
    induction n with
    | zero => exact False.elim (Nat.not_lt_zero _ pos)
    | succ n ih =>
      by_cases h : V n%2=1
      · exact ⟨n,by omega,h⟩
      · simp only [diff,sumRange,Nat.zero_add,Nat.add_zero] at pos
        obtain ⟨i,l,u⟩ := ih (by simp only [diff,Nat.add_zero]; omega)
        exact ⟨i,by omega,u⟩
  induction B with
  | zero => exact False.elim (Nat.not_lt_zero _ big)
  | succ B ih =>
    by_cases h : 1<diff B V (fun _ => 0)
    · obtain ⟨i,j,l,u,f,g⟩ := ih h
      exact ⟨i,j,l,by omega,f,g⟩
    · simp only [diff,sumRange,Nat.zero_add,Nat.add_zero] at big
      simp only [diff,Nat.add_zero] at h
      obtain ⟨i,l,u⟩ := one B (by simp only [diff,Nat.add_zero]; omega)
      exact ⟨i,B,l,by omega,u,by omega⟩

def vec (s B : Nat) := picked primeColor (route s) B
def row (B k : Nat) := k*B-1
def top (B k : Nat) := (k+2)*B-3

theorem half (s B k i : Nat) (pos : 0<k*B) :
    vec s B k i%2 = bit h1 (row B k) (corner (route s) B k*B+i) :=
  (color (k*B) _ pos).symm

def Turn (s B k : Nat) :=
  let r := row B k
  let t := top B k
  OddSegmentMass.Paid h1 s r (t-r) ∧
  ∃ i, r≤i ∧ i+1<t ∧
    TurnCertificate.dir (pathColumn h1 s) i ≠ TurnCertificate.dir (pathColumn h1 s) (i+1)

theorem flat {s B k : Nat} (pos : 0<B) (hk : 0<k) (fit : top B k≤s)
    (heavy : 1<diff B (vec s B k) (fun _ => 0))
    (eq : value h1 s (row B k)=value h1 s (top B k)) : Turn s B k := by
  have kp := Nat.mul_pos hk pos
  have e := edges (route s) B k pos
  have h : route s ((k+2)*B-2)=pathColumn h1 s (top B k) := rfl
  rw [h] at e
  obtain ⟨i,j,l,u,a,b⟩ := two _ _ heavy
  rw [half _ _ _ _ kp] at a b
  have len : top B k = row B k + (2*B-2) := by
    unfold top row
    rw [Nat.add_mul]
    omega
  rw [show corner (route s) B k*B+j=corner (route s) B k*B+i+(j-i) by omega] at b
  exact pair_turn (D:=j-i) (by omega) (by omega) fit eq (by omega) (by omega) a b

-- Sufficient pairwise separation at the raw sign scale implies
-- simultaneous separation of all nonempty combinations on the path.
theorem select {s w n A L E : Nat}
    (whole : (n+1)*2^w≤s+2) (final : s+2<(n+2)*2^w)
    (size : A≤n+1) (many : 2^(L+1)<A) (pos : 0<E)
    (sep : ∀ i j, i<A → j<A → i≠j →
      2*((n+1)*E)<diff (2^w) (block primeColor (2^w) 0 i) (block primeColor (2^w) 0 j)) :
    ∃ js : List Nat, js.Pairwise (· > ·) ∧ L≤js.length ∧
      TurnCode.Strong (2^w) E (vec s (2^w)) js ∧
      ∀ k∈js, 0<k ∧ k<n ∧ top (2^w) k≤s ∧
        (value h1 s (top (2^w) k)<value h1 s (row (2^w) k) ∨ Turn s (2^w) k) := by
  have hd : 0<2^w := Nat.pow_pos (by decide)
  have e : route s ((n+2)*2^w-2)=0 := by
    unfold route TurnCertificate.extend
    have := pathColumn_fit h1 s ((n+2)*2^w-2-1)
    omega
  have mv : Moves (corner (route s) (2^w)) n := by
    have bound := edges (route s) (2^w) n hd
    rw [e] at bound
    refine ⟨?_,fun i _ => moves (flow s) _ hd i⟩
    apply Nat.eq_zero_of_le_zero
    apply Nat.le_of_not_gt
    intro nz
    have := Nat.le_mul_of_pos_left (2^w) nz
    omega
  obtain ⟨js,order,bounds,len,code⟩ := TurnCode.extract primeColor mv size many sep
  refine ⟨js,order,len,code,?_⟩
  intro k hk
  obtain ⟨l,u⟩ := bounds k hk
  have fit : top (2^w) k≤s := by
    have := Nat.mul_le_mul_right (2^w) (show k+2≤n+1 by omega)
    unfold top
    omega
  refine ⟨l,u,fit,?_⟩
  have rt : row (2^w) k ≤ top (2^w) k := by
    unfold row top
    rw [Nat.add_mul]
    omega
  rcases Nat.lt_or_eq_of_le (DivisorGrid.down h1 s _ _ rt fit) with less|same
  · exact Or.inl less
  have one := code [k] (List.singleton_sublist.mpr hk) (by simp)
  apply Or.inr
  apply flat hd l fit _ same.symm
  have h : TurnCode.total (vec s (2^w)) [k] = vec s (2^w) k := by
    funext i; simp [TurnCode.total,add]
  apply Nat.lt_of_le_of_lt pos
  rw [← h]
  exact one

end Conjecture.TurnGreedyCode
