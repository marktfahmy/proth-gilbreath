import Conjecture.TurnPathRank

namespace Conjecture.TurnDistance
open TurnSpan RootLyapunov

def diff (B : Nat) (x y : Vec) :=
  sumRange (fun i => (x i+y i)%2) 0 B

theorem self {B x y} (same : Same B x y) : diff B x y=0 := by
  induction B with
  | zero => rfl
  | succ B ih =>
    have := same B (by omega)
    specialize ih (fun i hi => same i (by omega))
    unfold diff at *
    rw [sumRange,Nat.zero_add]
    omega

theorem flip (B : Nat) (x y : Vec) : diff B x y=diff B y x := by
  unfold diff
  simp only [Nat.add_comm]

theorem triangle (B : Nat) (x y z : Vec) : diff B x z ≤ diff B x y + diff B y z := by
  induction B with
  | zero => exact Nat.le_refl 0
  | succ B ih =>
    unfold diff at *
    rw [sumRange,sumRange,sumRange]
    omega

theorem combine (B : Nat) (x y z t : Vec) :
    diff B (add x y) (add z t) ≤ diff B x z + diff B y t := by
  induction B with
  | zero => exact Nat.le_refl 0
  | succ B ih =>
    unfold diff at *
    simp only [sumRange,add] at *
    omega

-- A word within E toggled coordinates of a binary span.
def Near (B E : Nat) (gs : List Vec) (x : Vec) :=
  ∃ y, Gen B gs y ∧ diff B x y ≤ E

theorem exact_code {B E gs x} (g : Gen B gs x) : Near B E gs x :=
  ⟨x,g,by rw [self (fun _ _ => rfl : Same B x x)]; omega⟩

theorem approximate {B E gs x} (l : List Vec)
    (g : Gen B l x) (each : ∀ z∈l, Near B E gs z) :
    Near B (l.length*E) gs x := by
  induction l generalizing x with
  | nil =>
    obtain ⟨z,h,e⟩ := g
    simp [codes] at h
    subst z
    exact exact_code (zero _ _ _ e)
  | cons z l ih =>
    rw [List.length_cons,Nat.succ_mul]
    have rest := fun a (ha : a∈l) => each a (List.mem_cons_of_mem z ha)
    rcases peel g with a|a
    · obtain ⟨u,mem,c⟩ := ih a rest
      exact ⟨u,mem,by omega⟩
    · obtain ⟨u,mem,c⟩ := ih a rest
      obtain ⟨v,f,h⟩ := each z (by simp)
      refine ⟨add u v,mem.xor f,?_⟩
      have j := combine B (add z x) z u v
      have t := triangle B x (add (add z x) z) (add u v)
      rw [self (show Same B x (add (add z x) z) by intro i _; unfold add; omega)] at t
      omega

theorem pack {B A E gs} {F : Nat → Vec}
    (close : ∀ i, i<A → Near B E gs (F i))
    (separate : ∀ i j, i<A → j<A → i≠j → 2*E < diff B (F i) (F j)) :
    A≤2^gs.length := by
  have pairs (i : Nat) (hi : i<A) : ∃ z∈codes gs, diff B (F i) z≤E := by
    obtain ⟨x,⟨y,mem,same⟩,le⟩ := close i hi
    have h := triangle B (F i) x y
    rw [self same] at h
    exact ⟨y,mem,by omega⟩
  let pick := fun i => if hi : i<A then Classical.choose (pairs i hi) else (fun _ => 0)
  have choice (i : Nat) (hi : i<A) : pick i∈codes gs ∧ diff B (F i) (pick i)≤E := by
    simp only [pick,hi,dite_eq_left]
    exact Classical.choose_spec (pairs i hi)
  have sub : (List.range A).map pick ⊆ codes gs := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact (choice i (List.mem_range.mp hi)).1
  have unique : ((List.range A).map pick).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro i j hi hj ne eq
    have u := List.mem_range.mp hi
    have v := List.mem_range.mp hj
    have r := (choice i u).2
    have l := (choice j v).2
    have h := triangle B (F i) (pick i) (F j)
    rw [flip B (pick i) (F j),eq] at h
    rw [eq] at r
    have := separate i j u v ne
    omega
  have h := unique.length_le_of_subset sub
  rwa [List.length_map,List.length_range,card] at h

end Conjecture.TurnDistance
