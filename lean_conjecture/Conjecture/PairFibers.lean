import Conjecture.BlockFibers

namespace Conjecture.PairFibers

open BlockFibers

private def leftNeighbors (a : Nat → Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | r+1, i => leftNeighbors a r i ++ [d a r (i+1)]

private theorem left_spec (a : Nat → Nat) (r i : Nat) :
    (leftNeighbors a r i).length = r ∧
    ∀ b, (∀ j, i<j → j≤i+r → b j=a j) →
      d b r i=endpointFold (leftNeighbors a r i) (b i) := by
  induction r with
  | zero => exact ⟨rfl,fun _ _ => rfl⟩
  | succ r ih =>
    refine ⟨by simp [leftNeighbors,ih.1],?_⟩
    intro b fixed
    have next := fixed_cone_value (a:=a) (b:=b) r (i+1)
      (fun j lo hi => fixed j (by omega) (by omega))
    simp only [d,leftNeighbors,endpointFold_append,endpointFold]
    rw [next,ih.2 b (fun j lo hi => fixed j lo (by omega))]
    exact Nat.add_comm _ _

private def nearValues (z T : Nat) : List Nat :=
  (List.range (z+T+1-(z-T))).map ((z-T)+·)

private theorem near_spec (z T : Nat) :
    (nearValues z T).length ≤ 2*T+1 ∧ ∀ x, x∈nearValues z T ↔ absDiff x z≤T := by
  constructor
  · simp only [nearValues,List.length_map,List.length_range]; omega
  · intro x
    simp only [nearValues,List.mem_map,List.mem_range,absDiff]
    constructor
    · rintro ⟨u,hu,rfl⟩; omega
    · intro small
      exact ⟨x-(z-T), by omega, by omega⟩

/-- The free input is an endpoint of one cone, strictly outside the other. -/
def Exclusive (r i t j e : Nat) : Prop :=
  ((e=i ∨ e=i+r) ∧ (e<j ∨ j+t<e)) ∨
  ((e=j ∨ e=j+t) ∧ (e<i ∨ i+r<e))

private theorem one_side (a : Nat → Nat) (r i t j e T : Nat)
    (endpoint : e=i ∨ e=i+r) (outside : e<j ∨ j+t<e) :
    ∃ xs : List Nat, xs.length ≤ 2^r*(2*T+1) ∧ ∀ b : Nat → Nat,
      (∀ u, u≠e → b u=a u) → (b e∈xs ↔ absDiff (d b r i) (d b t j)≤T) := by
  let picks := nearValues (d a t j) T
  have fibers (cs : List Nat) (width : cs.length=r) :
      (preimages cs picks).length ≤ 2^r*(2*T+1) := by
    have h := (preimages_spec cs picks).2
    rw [width] at h
    exact Nat.le_trans h (Nat.mul_le_mul_left _ (near_spec _ _).1)
  have stable (b : Nat → Nat) (same : ∀ u, u≠e → b u=a u) :
      d b t j=d a t j := fixed_cone_value t j (fun u lo hi => same u (by omega))
  rcases endpoint with eq|eq
  · subst e
    let cs := leftNeighbors a r i
    refine ⟨preimages cs picks, fibers cs (left_spec a r i).1, ?_⟩
    intro b same
    rw [(preimages_spec cs picks).1,stable b same,
      (left_spec a r i).2 b (fun u lo _ => same u (by omega))]
    exact (near_spec _ _).2 _
  · subst e
    let cs := endpointNeighbors a r i
    refine ⟨preimages cs picks,fibers cs (endpointNeighbors_length a r i),?_⟩
    intro b same
    rw [(preimages_spec cs picks).1,stable b same,
      difference_eq_endpointFold (a:=a) (b:=b) r i (fun u _ hi => same u (by omega))]
    exact (near_spec _ _).2 _

/-- For any distinct pair of cells, including nested or overlapping cones at
different depths, fixing all inputs except one exclusive endpoint leaves an
exact list of possible values there for a near collision of the two outputs. -/
theorem distinct_cell_fibers (a : Nat → Nat) (r i t j T : Nat) (distinct : i≠j ∨ r≠t) :
    ∃ e : Nat, Exclusive r i t j e ∧ ∃ xs : List Nat, xs.length≤2^(max r t)*(2*T+1) ∧
      ∀ b : Nat → Nat, (∀ u, u≠e → b u=a u) →
        (b e∈xs ↔ absDiff (d b r i) (d b t j)≤T) := by
  have choose : ∃ e, Exclusive r i t j e := by
    by_cases l : i<j
    · exact ⟨i,Or.inl ⟨Or.inl rfl,Or.inl l⟩⟩
    by_cases h : j<i
    · exact ⟨j,Or.inr ⟨Or.inl rfl,Or.inl h⟩⟩
    by_cases u : i+r<j+t
    · exact ⟨j+t,Or.inr ⟨Or.inr rfl,Or.inr u⟩⟩
    exact ⟨i+r,Or.inl ⟨Or.inr rfl,Or.inr (by omega)⟩⟩
  obtain ⟨e,ex⟩ := choose
  refine ⟨e,ex,?_⟩
  rcases ex with ⟨endpt,out⟩|⟨endpt,out⟩
  · obtain ⟨xs,size,spec⟩ := one_side a r i t j e T endpt out
    exact ⟨xs,Nat.le_trans size (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (Nat.le_max_left r t))),spec⟩
  · obtain ⟨xs,size,spec⟩ := one_side a t j r i e T endpt out
    refine ⟨xs,Nat.le_trans size (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (Nat.le_max_right r t))),?_⟩
    intro b same
    rw [spec b same]
    unfold absDiff
    omega

end Conjecture.PairFibers
