import Conjecture.TurnRows

namespace Conjecture.TurnDefects
open TurnSpan TurnCode TurnTileRank TurnGreedyCode TurnRows TurnAtlas
open RecordLoss MeshContent

def masked (m : Nat → Nat) (B r : Nat) (i u : Nat) :=
  m (d h1 r (i*B+u))

theorem carry {B E : Nat} {is : List Nat} {V U : Nat → Vec}
    (code : Strong B E V is)
    (same : ∀ i∈is, ∀ u, u<B → U i u=V i u) :
    Strong B E U is := by
  intro l sub ne
  have g := code l sub ne
  have eq (i : Nat) (hi : i<B) : total U l i = total V l i := by
    have e := fun j h => same j (sub.subset h) i hi
    clear sub ne g
    induction l with
    | nil => rfl
    | cons k l ih =>
      change U k i+total U l i = V k i+total V l i
      rw [e k (by simp),ih (fun j h => e j (by simp [h]))]
  have bound (n : Nat) (fit : n≤B) :
      TurnDistance.diff n (total U l) (fun _ => 0) = TurnDistance.diff n (total V l) (fun _ => 0) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      specialize ih (by omega)
      simp only [TurnDistance.diff,RootLyapunov.sumRange,Nat.zero_add] at ih ⊢
      rw [ih,eq n fit]
  rwa [bound B (Nat.le_refl _)]

def Index (s B r t i : Nat) :=
  pathColumn h1 s t ≤ i*B ∧ i*B+B+r ≤ pathColumn h1 s t+t+1

-- One fixed set of actual window locations works at every delay and
-- for every map preserving multiples of the conserved amplitude.
theorem fixed_tests {s w E F J r t : Nat} {js is : List Nat}
    (code : Strong (2^w) E (vec s (2^w)) js)
    (size : 2*J≤js.length)
    (inside : TurnPacking.Enclosed (2^w) r t js)
    (sorted : is.Pairwise (· < ·))
    (complete : ∀ i, i∈is ↔ Index s (2^w) r t i)
    (fit : 2^w≤r+1) (div : 2^w ∣ r+1) (cost : 2*(is.length*F)≤E)
    (rt : r≤t) (endpt : t≤s)
    (flat : value h1 s (r+1-2^w)=value h1 s t) :
    ∃ ks : List Nat, ks.Sublist is ∧ ks.length=J ∧ ks.Pairwise (fun i j => i+2≤j) ∧
      ∀ m : Nat → Nat, (∀ y, value h1 s t ∣ y → m y=y) →
      ∀ δ, δ<2^w → Strong (2^w+δ) (F/2^(ShiftMaskSum.ones w δ))
        (masked m (2^w) (r-δ)) ks := by
  let x := fun i => i*2^w
  let gs := is.map (windows h1 r x)
  have base : Base h1 (pathColumn h1 s) (2^w) r t 0 gs := by
    intro i lo hi
    apply member
    exact List.mem_map.mpr ⟨i,(complete i).mpr ⟨lo,by omega⟩,rfl⟩
  have available (i : Nat) (hi : i∈js) : Gen (2^w) gs (vec s (2^w) i) := by
    have a := packet (TurnLanes.flow s) (half_base base)
      (by rw [Nat.add_zero]; exact div) (Nat.pow_pos (by decide)) (inside i hi).1 (inside i hi).2
    have ident : filterRow 0=id := by funext z u; rfl
    rw [ident,List.map_id] at a
    exact a
  obtain ⟨ks,h,len,sep,strong,_⟩ := fixed (a:=h1) (r:=r) (x:=x) code size sorted fit cost available
  refine ⟨ks,h,len,sep,?_⟩
  intro m good δ lt
  have f₁ := DivisorGrid.down h1 s (r+1-2^w) (r-δ) (by omega) (by omega)
  have f₂ := DivisorGrid.down h1 s (r-δ) t (by omega) endpt
  have dv := TurnPathRank.divisible (s:=s) (r:=r-δ) (t:=t) (by omega) endpt (by omega)
  apply carry (strong δ lt)
  intro i hi u hu
  obtain ⟨lo,up⟩ := (complete i).mp (h.subset hi)
  exact good _ (dv (i*2^w+u) (by omega) (by omega))

end Conjecture.TurnDefects
