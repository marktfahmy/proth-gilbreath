import Conjecture.TurnDimension

namespace Conjecture.TurnPacking
open TurnSpan TurnCode TurnGreedyCode TurnTileRank RecordLoss

-- Any whole list of selected orders enclosed by the tile can be used.
def Enclosed (B r t : Nat) (js : List Nat) :=
  ∀ k∈js, r+1≤k*B ∧ (k+2)*B-2≤t+1

private theorem delta (w r : Nat) : ∃ δ, δ<2^w ∧ 2^w ∣ r+1+δ := by
  let B := 2^w
  let l := (r+1+B-1)/B
  have pos : 0<B := Nat.pow_pos (by decide)
  have h : r+1≤l*B ∧ l*B<r+1+B := DivisorGrid.rounded _ _ pos
  refine ⟨l*B-(r+1),?_,l,?_⟩
  · change _ < B; omega
  · change r+1+_ = B*l
    rw [Nat.mul_comm B]; omega

theorem phases {s w E r t : Nat} {js : List Nat}
    (code : Strong (2^w) E (vec s (2^w)) js) (fit : Enclosed (2^w) r t js)
    (res : List Nat)
    (cover : ∀ x, pathColumn h1 s t ≤ x → x+r≤pathColumn h1 s t+t →
      d h1 r x%2=1 → x%2^w∈res) :
    js.length ≤ 2*res.length := by
  obtain ⟨δ,lt,div⟩ := delta w r
  have h := TurnDimension.slab code (fun i h => (fit i h).1) (fun i h => (fit i h).2)
    (slots res cover lt) div lt
  simp only [List.length_map,List.length_append] at h
  omega

def around (l : List Nat) := l.flatMap (fun j => [j-1,j,j+1])

theorem around_size (l : List Nat) : (around l).length=3*l.length := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    unfold around at *
    rw [List.flatMap_cons,List.length_append,ih]
    simp [Nat.mul_add,Nat.add_comm]

-- Each covered interval meets at most three of the aligned B+δ windows.
theorem intervals {s w E r t : Nat} {js : List Nat}
    (code : Strong (2^w) E (vec s (2^w)) js) (fit : Enclosed (2^w) r t js)
    (starts : List Nat)
    (cover : ∀ x, pathColumn h1 s t ≤ x → x+r≤pathColumn h1 s t+t →
      d h1 r x%2=1 → ∃ y∈starts, y≤x ∧ x<y+2^w) :
    js.length ≤ 3*starts.length := by
  obtain ⟨δ,lt,div⟩ := delta w r
  let B := 2^w
  let cols := starts.map (fun i => i/B)
  let gs := (around cols).map (fun j => restrictRow h1 r (j*B))
  have pos : 0<B := Nat.pow_pos (by decide)
  have base : Base h1 (pathColumn h1 s) B r t δ gs := by
    intro j l u
    by_cases hit : j∈around cols
    · exact member (List.mem_map.mpr ⟨j,hit,rfl⟩)
    apply zero
    intro i hi
    unfold restrictRow
    apply Classical.byContradiction
    intro nz
    obtain ⟨y,mem,a,b⟩ := cover (j*B+i) (by omega) (by omega) (by omega)
    have rem := Nat.mod_add_div y B
    rw [Nat.mul_comm B] at rem
    have small := Nat.mod_lt y pos
    change j*B+i<y+B at b
    change δ<B at lt
    have one : j≤y/B+1 := by
      apply Nat.le_of_not_gt
      intro bad
      have := Nat.mul_le_mul_right B (Nat.succ_le_of_lt bad)
      rw [Nat.succ_mul,Nat.succ_mul] at this
      omega
    have two : y/B≤j+1 := by
      apply Nat.le_of_not_gt
      intro bad
      have := Nat.mul_le_mul_right B (Nat.succ_le_of_lt bad)
      rw [Nat.succ_mul,Nat.succ_mul] at this
      omega
    exact hit (List.mem_flatMap.mpr ⟨y/B,List.mem_map.mpr ⟨y,mem,rfl⟩,by simp; omega⟩)
  have h := TurnDimension.slab code (fun i h => (fit i h).1) (fun i h => (fit i h).2)
    base div lt
  rwa [show gs.length=3*starts.length by simp [gs,around_size,cols]] at h

end Conjecture.TurnPacking
