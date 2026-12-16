import Conjecture.TurnDistance

namespace Conjecture.TurnCode
open TurnDistance TurnSpan TurnMatrix ExploreNewton

def total (V : Nat → Vec) : List Nat → Vec
  | [] => fun _ => 0
  | i::l => add (V i) (total V l)

def Strong (B E : Nat) (V : Nat → Vec) (js : List Nat) :=
  ∀ l : List Nat, l.Sublist js → l≠[] → E<diff B (total V l) (fun _ => 0)

theorem inside {B : Nat} {V : Nat → Vec} {js l : List Nat} (h : l.Sublist js) :
    Gen B (js.map V) (total V l) := by
  induction h with
  | slnil => exact zero _ _ _ (by simp [total])
  | cons _ _ ih => exact ih.weaken _
  | cons_cons _ _ ih => exact ih.includeHead _

theorem prepend {B E k V js} (s : Strong B E V js)
    (far : ¬ Near B E (js.map V) (V k)) : Strong B E V (k::js) := by
  intro l sub ne
  cases sub with
  | cons _ h => exact s _ h ne
  | @cons_cons l _ _ h =>
    apply Nat.lt_of_not_ge
    intro close
    apply far
    refine ⟨_,inside h,?_⟩
    simpa [diff,total,add] using close

theorem select (B E : Nat) (V : Nat → Vec) (n : Nat) :
    ∃ js : List Nat, js.Pairwise (· > ·) ∧ (∀ i∈js, 0<i ∧ i≤n) ∧
      Strong B E V js ∧ ∀ i, 0<i → i≤n → Near B E (js.map V) (V i) := by
  induction n with
  | zero =>
    refine ⟨[],by simp,by simp,?_,by intro i h b; omega⟩
    intro l h
    simp at h
    simp [h]
  | succ n ih =>
    obtain ⟨js,order,bounds,strong,close⟩ := ih
    by_cases h : Near B E (js.map V) (V (n+1))
    · refine ⟨js,order,fun i e => ⟨(bounds i e).1,Nat.le_succ_of_le (bounds i e).2⟩,strong,?_⟩
      intro i l u
      rcases Nat.eq_or_lt_of_le u with e|e
      · rwa [e]
      · exact close i l (by omega)
    · refine ⟨(n+1)::js,List.pairwise_cons.mpr ⟨?_,order⟩,?_,prepend strong h,?_⟩
      · intro i hi
        have := bounds i hi
        omega
      · intro i hi
        rcases List.mem_cons.mp hi with e|e
        · omega
        · have := bounds i e; omega
      · intro i l u
        rcases Nat.eq_or_lt_of_le u with e|e
        · exact exact_code (member (by simp [e]))
        · obtain ⟨x,g,d⟩ := close i l (by omega)
          exact ⟨x,g.weaken _,d⟩

-- Use all complete blocks. Indices 0 and n are allowed for free, so that
-- the selected rows have their entire two-block cones inside the word.
theorem extract {n w A E L : Nat} {p : Vec} (f : Vec) (mv : Moves p n)
    (size : A≤n+1) (many : 2^(L+1)<A)
    (sep : ∀ i j, i<A → j<A → i≠j →
       2*((n+1)*E) < diff (2^w) (block f (2^w) 0 i) (block f (2^w) 0 j)) :
    ∃ js : List Nat, js.Pairwise (· > ·) ∧ (∀ i∈js, 0<i ∧ i<n) ∧ L≤js.length ∧
      Strong (2^w) E (fun k => block f (2^w) k (p k)) js := by
  let V := fun k => block f (2^w) k (p k)
  have pos : 0<n := by have := Nat.pow_pos (n:=L+1) (by decide : 0<2); omega
  obtain ⟨js,order,bounds,indep,close⟩ := select (2^w) E V (n-1)
  refine ⟨js,order,fun i h => by have := bounds i h; omega,?_,indep⟩
  let gs := V 0::V n::(js.map V)
  let ls := (List.range (n+1)).map V
  have each (z : Vec) (mem : z∈ls) : Near (2^w) E gs z := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
    have h := List.mem_range.mp hi
    by_cases a : i=0
    · exact exact_code (member (by simp [gs,a]))
    by_cases b : i=n
    · exact exact_code (member (by simp [gs,b]))
    obtain ⟨x,g,d⟩ := close i (by omega) (by omega)
    exact ⟨x,(g.weaken _).weaken _,d⟩
  have obs (k : Nat) (_ : 0≤k) (hk : k≤n) :
      Gen (2^w) ls (block f (2^w) k (p k)) :=
    member (List.mem_map.mpr ⟨k,List.mem_range.mpr (by omega),rfl⟩)
  have c (i : Nat) (hi : i<A) : Near (2^w) ((n+1)*E) gs (block f (2^w) 0 i) := by
    have h := recover_all mv f w 0 ls obs 0 n (by omega) (by omega) i (by omega)
    have z := approximate ls h each
    rwa [show ls.length=n+1 by simp [ls]] at z
  have le := pack c sep
  have eq : gs.length=js.length+2 := by simp [gs]
  apply Nat.le_of_not_gt
  intro bad
  exact Nat.not_lt_of_le (Nat.le_trans le
    (Nat.pow_le_pow_right (by decide : 0<2) (show gs.length≤L+1 by omega))) many

end Conjecture.TurnCode
