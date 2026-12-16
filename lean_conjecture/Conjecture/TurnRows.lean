import Conjecture.TurnAggregate

namespace Conjecture.TurnRows
open TurnSpan TurnCode TurnDistance TurnDimension

-- A separated family cannot fit within half its separation of a smaller space.
theorem near_bound {B E T : Nat} {xs gs : List Vec}
    (sep : Separated B E xs) (cost : 2*T≤E)
    (within : ∀ x∈xs, Near B T gs x) : xs.length≤2^gs.length := by
  classical
  have pick (x : Vec) (mem : x∈xs) : ∃ y∈codes gs, diff B x y≤T := by
    obtain ⟨v,⟨z,h,e⟩,b⟩ := within x mem
    have d := triangle B x v z
    rw [self e] at d
    exact ⟨z,h,by omega⟩
  let f := fun x => if h : x∈xs then Classical.choose (pick x h) else x
  have ok (x : Vec) (mem : x∈xs) : f x∈codes gs ∧ diff B x (f x) ≤ T := by
    simp only [f,dite_eq_left mem]
    exact Classical.choose_spec (pick x mem)
  have incl : xs.map f ⊆ codes gs := by
    intro v mem
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp mem
    exact (ok x m).1
  have nd : (xs.map f).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ sep
    intro x y u v far e
    have a := (ok x u).2
    have b := (ok y v).2
    have d := triangle B x (f x) y
    rw [e,flip B (f y) y] at d
    rw [e] at a
    omega
  have := nd.length_le_of_subset incl
  rwa [List.length_map,card] at this

theorem separate (B F : Nat) (U : Nat → Vec) (is : List Nat) :
    ∃ ks : List Nat, ks.Sublist is ∧ Strong B F U ks ∧ ∀ i∈is, Near B F (ks.map U) (U i) := by
  induction is with
  | nil => exact ⟨[],.slnil,by intro l sub ne; simp at sub; contradiction,by simp⟩
  | cons i is ih =>
    obtain ⟨ks,sub,h,cl⟩ := ih
    by_cases e : Near B F (ks.map U) (U i)
    · refine ⟨ks,sub.cons i,h,?_⟩
      intro k hi
      rcases List.mem_cons.mp hi with l|l
      · exact l ▸ e
      · exact cl k l
    · refine ⟨i::ks,sub.cons_cons i,prepend h e,?_⟩
      intro k hi
      rcases List.mem_cons.mp hi with l|l
      · exact exact_code (member (by simp [l]))
      · obtain ⟨z,m,u⟩ := cl k l
        exact ⟨z,m.weaken _,u⟩

theorem replace_rows {B E F : Nat} {V U : Nat → Vec} {js is : List Nat}
    (code : Strong B E V js) (available : ∀ i∈js, Gen B (is.map U) (V i))
    (cost : 2*(is.length*F)≤E) :
    ∃ ks : List Nat, ks.Sublist is ∧ js.length≤ks.length ∧ Strong B F U ks := by
  obtain ⟨ks,sub,h,cl⟩ := separate B F U is
  have approx (x : Vec) (mem : x∈codes (js.map V)) : Near B (is.length*F) (ks.map U) x := by
    obtain ⟨l,u,s⟩ := decode (B:=B) (js:=js) (V:=V) (x:=x) ⟨x,mem,fun _ _ => rfl⟩
    have go : Gen B (is.map U) (total V l) := by
      have cond (i) (hi : i∈l) := available i (u.subset hi)
      clear s u
      induction l with
      | nil => exact zero _ _ _ (by simp [total])
      | cons i l ih => exact (cond i (by simp)).xor (ih (fun i hi => cond i (by simp [hi])))
    have r := approximate (is.map U) (go.eqv (fun i hi => (s i hi).symm))
      (gs:=ks.map U) (E:=F) (by
        intro y hy
        obtain ⟨i,m,rfl⟩ := List.mem_map.mp hy
        exact cl _ m)
    rwa [List.length_map] at r
  have cmp := near_bound (pairwise code) cost approx
  rw [card,List.length_map,List.length_map] at cmp
  exact ⟨ks,sub,(Nat.pow_le_pow_iff_right (by decide : 1<2)).mp cmp,h⟩

theorem space (js : List Nat) (sorted : js.Pairwise (· < ·)) (J : Nat)
    (size : 2*J≤js.length) :
    ∃ ks : List Nat, ks.Sublist js ∧ ks.length=J ∧ ks.Pairwise (fun a b => a+2≤b) := by
  induction J generalizing js with
  | zero => exact ⟨[],List.nil_sublist _,rfl,by simp⟩
  | succ J ih =>
    match js with
    | [] | [_] => simp at size <;> omega
    | i::j::l =>
      simp only [List.pairwise_cons] at sorted
      simp only [List.length_cons] at size
      obtain ⟨ks,sub,len,sp⟩ := ih l sorted.2.2 (by omega)
      refine ⟨i::ks,(sub.cons j).cons_cons i,by simp [len],List.pairwise_cons.mpr ⟨?_,sp⟩⟩
      intro x hx
      have lt := sorted.1 j (by simp)
      have hi := sorted.2.1 x (sub.subset hx)
      omega

-- Selecting the same starting columns simultaneously at every earlier row.
def windows (a : Vec) (r : Nat) (x : Vec) (i : Nat) := restrictRow a r (x i)

theorem prefixes {a x : Vec} {r B F : Nat} {ks : List Nat}
    (code : Strong B F (windows a r x) ks) (w : Nat) (δ : Nat) (lt : δ<2^w) (fit : δ≤r) :
    Strong (B+δ) (F/2^(ShiftMaskSum.ones w δ)) (windows a (r-δ) x) ks := by
  obtain ⟨ms,eq,len⟩ := TurnAggregate.decompose w δ lt
  have agree (i : Nat) (_ : i∈ks) :
      Same B (windows a r x i) (d (windows a (r-δ) x i) (RankObstructions.jumps ms)) := by
    intro u _
    unfold windows
    rw [TurnTileRank.translate,eq,Nat.sub_add_cancel fit]
    rfl
  have h := TurnLift.before code agree
  rwa [eq,len] at h


-- Actual window rows in increasing order, selected once for all delays.
theorem fixed {a x : Vec} {V : Nat → Vec} {js is : List Nat} {r w E F J : Nat}
    (code : Strong (2^w) E V js) (size : 2*J≤js.length)
    (sorted : is.Pairwise (· < ·))
    (fit : 2^w≤r+1) (cost : 2*(is.length*F)≤E)
    (available : ∀ i∈js, Gen (2^w) (is.map (windows a r x)) (V i)) :
    ∃ ks : List Nat, ks.Sublist is ∧ ks.length=J ∧ ks.Pairwise (fun i j => i+2≤j) ∧
      (∀ δ, δ<2^w → Strong (2^w+δ) (F/2^(ShiftMaskSum.ones w δ)) (windows a (r-δ) x) ks) ∧
      (F+1)^J*(2^J+1)^w ≤
        RootLyapunov.sumRange (fun δ => TurnMinors.count (2^w+δ) ks (windows a (r-δ) x))
          0 (2^w)*(2^J)^w := by
  obtain ⟨us,sub,large,far⟩ := replace_rows code available cost
  obtain ⟨ks,k,eq,sep⟩ := space us (sorted.sublist sub) J (Nat.le_trans size large)
  have h : Strong (2^w) F (windows a r x) ks :=
    fun l u e => far l (u.trans k) e
  have c (δ : Nat) (lt : δ<2^w) := prefixes h w δ lt (by omega)
  exact ⟨ks,k.trans sub,eq,sep,c,TurnAggregate.incidence eq (fun δ => windows a (r-δ) x) c⟩

end Conjecture.TurnRows
