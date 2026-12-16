import Conjecture.TurnGreedyCode

namespace Conjecture.TurnDimension
open TurnSpan TurnDistance TurnCode TurnTileRank TurnAtlas TurnGreedyCode

def Separated (B E : Nat) (xs : List Vec) :=
  xs.Pairwise (fun x y => E < diff B x y)

theorem translate (B : Nat) (x y z : Vec) : diff B (add z x) (add z y)=diff B x y := by
  unfold diff
  have e : (fun i => (add z x i + add z y i)%2) = (fun i => (x i+y i)%2) := by
    funext i; unfold add; omega
  rw [e]

theorem decode {B : Nat} {V : Nat → Vec} {js : List Nat} {x : Vec}
    (gen : Gen B (js.map V) x) :
    ∃ l : List Nat, l.Sublist js ∧ Same B x (total V l) := by
  induction js generalizing x with
  | nil =>
    obtain ⟨y,e,s⟩ := gen
    rw [List.map_nil,codes,List.mem_singleton] at e
    subst y
    exact ⟨[],by simp,s⟩
  | cons i js ih =>
    rw [List.map_cons] at gen
    rcases peel gen with h|h
    · obtain ⟨l,u,s⟩ := ih h
      exact ⟨l,u.cons i,s⟩
    · obtain ⟨l,u,s⟩ := ih h
      refine ⟨i::l,u.cons_cons i,?_⟩
      intro t ht
      have := s t ht
      unfold add at this
      rw [total]
      unfold add
      omega

theorem pairwise {B E : Nat} {V : Nat → Vec} {js : List Nat} (h : Strong B E V js) :
    Separated B E (codes (js.map V)) := by
  induction js with
  | nil => simp [Separated,codes]
  | cons i js ih =>
    specialize ih (fun l sub ne => h l (sub.cons i) ne)
    rw [List.map_cons,codes,Separated,List.pairwise_append,List.pairwise_map]
    refine ⟨ih,?_,?_⟩
    · simpa only [translate] using (show List.Pairwise (fun a b => E<diff B a b) _ from ih)
    intro a ha b hb
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
    have ga : Gen B (js.map V) a := ⟨a,ha,fun _ _ => rfl⟩
    have gy : Gen B (js.map V) y := ⟨y,hy,fun _ _ => rfl⟩
    obtain ⟨l,sub,s⟩ := decode (ga.xor gy)
    have large := h (i::l) (sub.cons_cons i) (by simp)
    have close : Same B (total V (i::l)) (add a (add (V i) y)) := by
      intro t ht
      have := s t ht
      rw [total]
      unfold add at *
      omega
    have z := triangle B (total V (i::l)) (add a (add (V i) y)) (fun _ => 0)
    rw [self close,Nat.zero_add] at z
    apply Nat.lt_of_lt_of_le large
    simpa [diff,add] using z

theorem compare {B E : Nat} {xs gs : List Vec} (sep : Separated B E xs)
    (within : ∀ x∈xs, Gen B gs x) : xs.length≤2^gs.length := by
  classical
  let f := fun x => if h : Gen B gs x then Classical.choose h else x
  have prop (x : Vec) (mem : x∈xs) : f x∈codes gs ∧ Same B x (f x) := by
    simp only [f,within x mem,dite_eq_left]
    exact Classical.choose_spec (within x mem)
  have incl : xs.map f ⊆ codes gs := by
    intro v mem
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp mem
    exact (prop x m).1
  have nd : (xs.map f).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ sep
    intro x y u v far e
    have a := (prop x u).2
    have b := (prop y v).2
    have eq : Same B x y := fun i hi =>
      (a i hi).trans ((congrArg (fun z : Vec => z i%2) e).trans (b i hi).symm)
    rw [self eq] at far
    omega
  have := nd.length_le_of_subset incl
  rwa [List.length_map,card] at this

theorem dimension {B E : Nat} {V : Nat → Vec} {js : List Nat} {gs : List Vec}
    (h : Strong B E V js) (rows : ∀ i∈js, Gen B gs (V i)) : js.length ≤ gs.length := by
  have all (x : Vec) (mem : x ∈ codes (js.map V)) : Gen B gs x := by
    obtain ⟨l,sub,s⟩ := decode (B:=B) (js:=js) (V:=V) (x:=x) ⟨x,mem,fun _ _ => rfl⟩
    have go : Gen B gs (total V l) := by
      have cond (i) (hi : i∈l) := rows i (sub.subset hi)
      clear sub s
      induction l with
      | nil => exact zero _ _ _ (by simp [total])
      | cons i l ih => exact (cond i (by simp)).xor (ih (fun i m => cond i (by simp [m])))
    exact go.eqv (fun i hi => (s i hi).symm)
  have le := compare (pairwise h) all
  rw [card,List.length_map] at le
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp le

-- Any base spanning all selected blocks in a group must itself have
-- at least as many independent generators, even with an unaligned start.
theorem slab {w s E r t δ : Nat} {js : List Nat} {gs : List Vec}
    (h : Strong (2^w) E (vec s (2^w)) js)
    (lo : ∀ k∈js, r+1≤k*2^w)
    (hi : ∀ k∈js, (k+2)*2^w-2≤t+1)
    (base : Base h1 (RecordLoss.pathColumn h1 s) (2^w) r t δ gs)
    (aligned : 2^w ∣ r+1+δ) (small : δ<2^w) :
    js.length ≤ gs.length := by
  have g := dimension (gs:=gs.map (filterRow δ)) h
    (fun k mem => packet (TurnLanes.flow s) (half_base base) aligned small
      (lo k mem) (hi k mem))
  rwa [List.length_map] at g

end Conjecture.TurnDimension
