import Conjecture.TurnMinors

namespace Conjecture.TurnLift
open TurnSpan TurnCode TurnDistance TurnTileRank RankObstructions TurnAtlas

theorem preimage {gs : List Vec} {B t : Nat} {v : Vec}
    (img : Gen B (gs.map (filterRow t)) v) :
    ∃ z, Gen (B+t) gs z ∧ Same B v (d z t) := by
  induction gs generalizing v with
  | nil =>
    obtain ⟨x,mem,h⟩ := img
    simp [codes] at mem
    subst x
    have eq (l i : Nat) : d (fun _ => 0) l i = 0 := by
      induction l generalizing i with
      | zero => rfl
      | succ l ih => rw [d,ih,ih]; rfl
    exact ⟨_,zero (B+t) [] (fun _ => 0) (by simp),fun i hi => by rw [eq]; exact h i hi⟩
  | cons g gs ih =>
    rw [List.map_cons] at img
    rcases peel img with a|b
    · obtain ⟨z,gen,rel⟩ := ih a
      exact ⟨z,gen.weaken _,rel⟩
    · obtain ⟨z,gen,rel⟩ := ih b
      refine ⟨_,gen.includeHead g,?_⟩
      intro i hi
      have eq := rel i hi
      unfold add filterRow at eq
      rw [linear]
      omega

theorem lift_sum {B t : Nat} {V W : Nat → Vec} {l : List Nat}
    (agree : ∀ i∈l, Same B (V i) (d (W i) t)) :
    Same B (total V l) (d (total W l) t) := by
  induction l with
  | nil =>
    have eq (r i : Nat) : d (fun _ => 0) r i = 0 := by
      induction r generalizing i with
      | zero => rfl
      | succ n ih => rw [d,ih,ih]; rfl
    intro i _
    simp [total,eq]
  | cons k l ih =>
    specialize ih (fun i h => agree i (List.mem_cons_of_mem k h))
    intro i hi
    have e := agree k (by simp) i hi
    have f := ih i hi
    rw [total,total,linear]
    unfold add
    omega

theorem before {B E : Nat} {V W : Nat → Vec} {js ms : List Nat}
    (code : Strong B E V js)
    (agree : ∀ i∈js, Same B (V i) (d (W i) (jumps ms))) :
    Strong (B+jumps ms) (E/2^ms.length) W js := by
  intro l sub ne
  have eq := lift_sum (l:=l) (fun i h => agree i (sub.subset h))
  have bound := code l sub ne
  have w : diff B (total V l) (fun _ => 0) = ones (total W l) (jumps ms) 0 B := by
    have f (n : Nat) (fit : n≤B) :
        diff n (total V l) (fun _ => 0) = ones (total W l) (jumps ms) 0 n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        specialize ih (by omega)
        simp only [ones,diff,RootLyapunov.sumRange,Nat.zero_add,Nat.add_zero] at ih ⊢
        rw [ih,eq n fit]
    exact f _ (Nat.le_refl _)
  have m := mass_transfer (total W l) 0 0 B ms
  rw [Nat.zero_add] at m
  rw [w] at bound
  rw [Nat.div_lt_iff_lt_mul (by exact Nat.pow_pos (by decide)),Nat.mul_comm]
  simpa only [ones,diff,d,Nat.add_zero] using Nat.lt_of_lt_of_le bound m

-- A code in the filtered observations already has a code of the same
-- dimension in the unfiltered space with a quantified distance loss.
theorem lift_code {B E : Nat} {gs : List Vec} {V : Nat → Vec} {js ms : List Nat}
    (code : Strong B E V js)
    (gen : ∀ k∈js, Gen B (gs.map (filterRow (jumps ms))) (V k)) :
    ∃ W : Nat → Vec, Strong (B+jumps ms) (E/2^ms.length) W js ∧
      ∀ i∈js, Gen (B+jumps ms) gs (W i) ∧ Same B (V i) (d (W i) (jumps ms)) := by
  classical
  let W := fun i => if h : i∈js then Classical.choose (preimage (gen i h)) else (fun _ => 0)
  have ok (i : Nat) (hi : i∈js) :
      Gen (B+jumps ms) gs (W i) ∧ Same B (V i) (d (W i) (jumps ms)) := by
    simp only [W,dite_eq_left hi]
    exact Classical.choose_spec (preimage (gen i hi))
  exact ⟨W,before code (fun i h => (ok i h).2),ok⟩

open TurnGreedyCode RecordLoss

theorem slab {s w E r t : Nat} {js ms : List Nat} {gs : List Vec}
    (code : Strong (2^w) E (vec s (2^w)) js) (fit : TurnPacking.Enclosed (2^w) r t js)
    (base : Base h1 (pathColumn h1 s) (2^w) r t (jumps ms) gs)
    (div : 2^w ∣ r+1+jumps ms) (small : jumps ms<2^w) :
    ∃ W : Nat → Vec, Strong (2^w+jumps ms) (E/2^ms.length) W js ∧
      ∀ i∈js, Gen (2^w+jumps ms) gs (W i) ∧
        Same (2^w) (vec s (2^w) i) (d (W i) (jumps ms)) :=
  lift_code code (fun i h => packet (TurnLanes.flow s) (half_base base) div small
    (fit i h).1 (fit i h).2)

end Conjecture.TurnLift
