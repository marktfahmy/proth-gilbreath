import Conjecture.TurnAtlas

namespace Conjecture.TurnPathRank
open TurnSpan TurnTileRank TurnAtlas TurnLanes RecordLoss GreedyFootprint MeshContent

def Low (s w J r t : Nat) : Prop :=
  ∃ (δ : Nat) (gs : List Vec), δ<2^w ∧ 2^w ∣ r+1+δ ∧ gs.length≤J ∧
    Base h1 (pathColumn h1 s) (2^w) r t δ gs

theorem cover_slots {s w r t J : Nat} (js : List Nat)
    (h : ∀ x, pathColumn h1 s t ≤ x → x+r≤pathColumn h1 s t+t →
      d h1 r x%2=1 → x%2^w∈js)
    (few : 2*js.length≤J) : Low s w J r t := by
  let B := 2^w
  have pos : 0<B := Nat.pow_pos (by decide)
  let l := (r+1+B-1)/B
  have e : r+1≤l*B ∧ l*B<r+1+B := DivisorGrid.rounded _ _ pos
  let δ := l*B-(r+1)
  have lt : δ<B := by unfold δ; omega
  exact ⟨δ,_,lt,⟨l,by change r+1+δ=B*l; rw [Nat.mul_comm]; unfold δ; omega⟩,
    by simp only [List.length_map,List.length_append]; omega,slots js h lt⟩

theorem divisible {s r t : Nat} (rt : r≤t) (fit : t≤s)
    (flat : value h1 s r=value h1 s t) :
    ∀ x, pathColumn h1 s t ≤ x → x+r ≤ pathColumn h1 s t + t →
      value h1 s t ∣ d h1 r x := by
  have eq : d h1 r (leaf (d h1 r) (t-r) (pathColumn h1 s t)) =
      d (d h1 r) (t-r) (pathColumn h1 s t) := by
    rw [← path_restart h1 s r t rt fit,← d_restart,Nat.add_sub_of_le rt]
    exact flat
  have div := lossless_divides _ _ _ eq
  rw [← d_restart,Nat.add_sub_of_le rt] at div
  exact fun x l h => div x l (by omega)

theorem even_free {s w J r t : Nat} (rt : r≤t) (fit : t≤s)
    (flat : value h1 s r=value h1 s t)
    (even : value h1 s t%2=0) : Low s w J r t := by
  apply cover_slots []
  · intro x l h bit
    have := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero even)
      (divisible rt fit flat x l h))
    omega
  · simp

def Thin (s w J a : Nat) :=
  ∀ r t, a≤r → r≤t → t≤s → value h1 s r=value h1 s t →
    value h1 s t%2=1 → Low s w J r t

theorem pay {s w J a : Nat} (thin : Thin s w J a) (t : Nat) (lo : a≤t) (fit : t≤s) :
    ∃ h, Tiles primeColor (route s) w (a+1) (t+2) h ∧
      h ≤ (value h1 s a-value h1 s t+1)*(J+2) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    let v := value h1 s
    obtain ⟨r,⟨ar,e⟩,first⟩ := least_nat_witness
      (P:=fun r => a≤r ∧ v r=v t) ⟨t,lo,rfl⟩
    have rt : r≤t := first _ ⟨lo,rfl⟩
    have p : Low s w J r t := by
      by_cases odd : v t%2=1
      · exact thin r t ar rt fit e odd
      · exact even_free rt fit e (by change v t%2=0; omega)
    obtain ⟨δ,gs,b,dv,cost,base⟩ := p
    have prev : ∃ h, Tiles primeColor (route s) w (a+1) (r+1) h ∧
        h ≤ (v a-v t)*(J+2) := by
      by_cases eq : r=a
      · subst r; exact ⟨0,.nil,Nat.zero_le _⟩
      obtain ⟨h,g,bound⟩ := ih (r-1) (by omega) (by omega) (by omega)
      rw [show r-1+2=r+1 by omega] at g
      have ne : v (r-1)≠v t := fun f => by have := first _ ⟨by omega,f⟩; omega
      have p₁ : v (r-1)≤v a := DivisorGrid.down _ _ _ _ (by omega) (by omega)
      have p₂ : v t ≤ v (r-1) := DivisorGrid.down _ _ _ _ (by omega) fit
      exact ⟨h,g,Nat.le_trans bound
        (Nat.mul_le_mul_right _ (show v a-v (r-1)+1≤v a-v t by omega))⟩
    obtain ⟨h,g,bound⟩ := prev
    refine ⟨_,Tiles.step g (by omega) b dv gs (half_base base),?_⟩
    change h+gs.length+2 ≤ (v a-v t+1)*(J+2)
    rw [Nat.add_mul,Nat.one_mul]
    omega

theorem greedy {s w b J n : Nat}
    (whole : (n+1)*2^w≤s+2) (final : s+2<(n+2)*2^w)
    (start : 2^b*2^w≤s+1) (thin : Thin s w J (2^b*2^w-1)) :
    ∃ lib : List Vec,
      lib.length≤2^b*2^((value h1 s (2^b*2^w-1)-value h1 s s+1)*(J+2)) ∧
      ∀ j, j≤n → ∃ v∈lib, Same (2^w) (fun i => primeColor (j*2^w+i)) v := by
  have pos : 0<2^b*2^w := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  obtain ⟨h,tiles,le⟩ := pay thin s (by omega) (Nat.le_refl _)
  rw [Nat.sub_add_cancel pos] at tiles
  obtain ⟨lib,e,ok⟩ := prime_dictionary whole final tiles
  exact ⟨lib,e ▸ Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<2) le),ok⟩

end Conjecture.TurnPathRank
