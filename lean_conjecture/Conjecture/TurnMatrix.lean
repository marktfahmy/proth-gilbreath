import Conjecture.TurnSpan

namespace Conjecture.TurnMatrix
open TurnSpan TurnPairs ExploreNewton

-- Common aligned origin for all B residues.
def corner (p : Vec) (B k : Nat) :=
  (p ((k+2)*B-2)+B-1)/B

theorem edges (p : Vec) (B k : Nat) (pos : 0<B) :
    p ((k+2)*B-2) ≤ corner p B k*B ∧
    corner p B k*B < p ((k+2)*B-2)+B :=
  DivisorGrid.rounded _ _ pos

theorem moves {p : Vec} (flow : Flow p) (B : Nat) (pos : 0<B) :
    Flow (corner p B) := by
  intro k
  have e₁ := edges p B k pos
  have e₂ := edges p B (k+1) pos
  have eq : (k+1+2)*B=(k+2)*B+B := by rw [show k+1+2=k+2+1 by rfl,Nat.succ_mul]
  have h := span flow ((k+2)*B-2) ((k+1+2)*B-2) (by rw [eq]; omega)
  rw [eq] at e₂ h
  constructor
  · apply Nat.le_of_not_gt
    intro bad
    have := Nat.mul_le_mul_right B (Nat.succ_le_of_lt bad)
    rw [Nat.succ_mul] at this
    omega
  · apply Nat.le_of_not_gt
    intro bad
    have := Nat.mul_le_mul_right B (Nat.succ_le_of_lt bad)
    rw [Nat.succ_mul,Nat.succ_mul] at this
    omega

def block (f : Vec) (B k j : Nat) := restrictRow f (k*B) (j*B)

theorem rule (f : Vec) (w k j : Nat) :
    Same (2^w) (block f (2^w) (k+1) j)
      (add (block f (2^w) k j) (block f (2^w) k (j+1))) := by
  unfold block
  rw [Nat.succ_mul,Nat.succ_mul]
  exact jump _ _ _ _

-- Recover each whole row of blocks from any one known block and the row above.
theorem recover_all {q : Vec} {n : Nat} (path : Moves q n)
    (f : Vec) (w P : Nat) (gs : List Vec)
    (obs : ∀ k, P≤k → k≤n → Gen (2^w) gs (block f (2^w) k (q k)))
    (r t : Nat) (fit : r+t=n) (lo : P≤r) :
    ∀ j, j≤t → Gen (2^w) gs (block f (2^w) r j) := by
  induction t generalizing r with
  | zero =>
    intro j hj
    rw [show j=q r by rw [show r=n by omega,path.1]; omega]
    exact obs _ lo (by omega)
  | succ t ih =>
    have top := ih (r+1) (by omega) (by omega)
    have step (j : Nat) (h : j≤t) := recover (rule f w r j) (top j h)
    have bound : q r ≤ t+1 := by
      have qle (i l : Nat) (endpt : i+l=n) : q i ≤ l := by
        induction l generalizing i with
        | zero => rw [show i=n by omega,path.1]; omega
        | succ l ih =>
          have := ih (i+1) (by omega)
          have := path.2 i (by omega)
          omega
      exact qle r _ fit
    have center := obs r lo (by omega)
    have left (l : Nat) (hl : l≤q r) :
        Gen (2^w) gs (block f (2^w) r (q r-l)) := by
      induction l with
      | zero => exact center
      | succ l ih =>
        apply (step _ (by omega)).mpr
        rw [show q r-(l+1)+1=q r-l by omega]
        exact ih (by omega)
    have right (l : Nat) (hl : q r+l≤t+1) :
        Gen (2^w) gs (block f (2^w) r (q r+l)) := by
      induction l with
      | zero => exact center
      | succ l ih =>
        exact (step (q r+l) (by omega)).mp (ih (by omega))
    intro j hj
    by_cases h : j≤q r
    · simpa [Nat.sub_sub_self h] using left (q r-j) (by omega)
    · simpa [Nat.add_sub_of_le (show q r≤j by omega)] using right (j-q r) (by omega)

theorem shifted {q : Vec} {n : Nat} (path : Moves q n)
    (f : Vec) (w b : Nat) (gs : List Vec)
    (obs : ∀ k, 2^b≤k → k≤n → Gen (2^w) gs (block f (2^w) k (q k)))
    (j : Nat) (fit : j+2^b≤n) :
    Gen (2^w) gs (add (block f (2^w) 0 j) (block f (2^w) 0 (j+2^b))) := by
  have g := recover_all path f w _ gs obs (2^b) (n-2^b) (by omega) (Nat.le_refl _) j (by omega)
  apply g.eqv
  intro i _
  unfold block restrictRow add
  dsimp only
  rw [Nat.zero_mul,Nat.add_mul, Nat.add_right_comm (j*2^w) (2^b*2^w) i,
    ← Nat.pow_add,← Nat.zero_add (2^(b+w)),frobenius_jump,← Nat.add_mod,Nat.zero_add]

def book (f : Vec) (B P : Nat) (gs : List Vec) :=
  (List.range P).flatMap (fun j => (codes gs).map (add (block f B 0 j)))

theorem size (f : Vec) (B P : Nat) (gs : List Vec) :
    (book f B P gs).length=P*2^gs.length := by
  have aux (js : List Nat) :
      (js.flatMap (fun j => (codes gs).map (add (block f B 0 j)))).length =
        js.length*2^gs.length := by
    induction js with
    | nil => simp
    | cons j js ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,card,ih,
        List.length_cons,Nat.succ_mul,Nat.add_comm]
  unfold book
  rw [aux,List.length_range]

theorem compression {q : Vec} {n : Nat} (path : Moves q n)
    (f : Vec) (w b : Nat) (gs : List Vec)
    (obs : ∀ k, 2^b≤k → k≤n → Gen (2^w) gs (block f (2^w) k (q k)))
    (j : Nat) (fit : j≤n) :
    ∃ v ∈ book f (2^w) (2^b) gs, Same (2^w) (block f (2^w) 0 j) v := by
  have pos : 0<2^b := Nat.pow_pos (by decide)
  have aux (i : Nat) (hi : i≤n) :
      ∃ t, t<2^b ∧ Gen (2^w) gs (add (block f (2^w) 0 t) (block f (2^w) 0 i)) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases h : i<2^b
      · exact ⟨i,h,zero _ _ _ (by intro z _; unfold add; omega)⟩
      obtain ⟨t,ht,g⟩ := ih (i-2^b) (by omega) (by omega)
      have e := shifted path f w b gs obs (i-2^b) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at e
      exact ⟨t,ht,(g.xor e).eqv (by intro z _; unfold add; omega)⟩
  obtain ⟨t,ht,x,hx,h⟩ := aux j fit
  refine ⟨_,List.mem_flatMap.mpr ⟨t,List.mem_range.mpr ht,List.mem_map.mpr ⟨x,hx,rfl⟩⟩,?_⟩
  intro z hz
  have := h z hz
  unfold add at *
  omega

end Conjecture.TurnMatrix
