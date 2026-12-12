import Conjecture.ResidueGraft
import Conjecture.WindowCompact

namespace Conjecture.ColorGraft

/-- Positive positions start+1 through start+length, inclusive. -/
noncomputable def survivorCount (c : Nat → Bool) (D start length : Nat) : Nat :=
  ResidueGraft.windowCount (Survives c D) start length

/-- Finite colored-sieve certificates for a common shift and a common palette
can be glued across all scales, even if the finite colorings differ. -/
theorem simultaneous_survivor_windows (D : Nat) (palette : Nat → Bool → Prop)
    (start length quota : Nat → Nat)
    (finite : ∀ k, ∃ c : Nat → Bool, (∀ q, palette q (c q)) ∧
      ∀ i, i<k → quota i ≤ survivorCount c D (start i) (length i)) :
    ∃ c : Nat → Bool, (∀ q, palette q (c q)) ∧
      ∀ i, quota i ≤ survivorCount c D (start i) (length i) := by
  classical
  let OK (k : Nat) (c : Nat → Bool) := (∀ q, palette q (c q)) ∧
    ∀ i, i<k → quota i ≤ survivorCount c D (start i) (length i)
  let readColor (u : Nat → Nat) := fun q => decide (0<u q)
  let CW (k : Nat) (u : Nat → Nat) := (∀ q, u q≤1) ∧ OK k (readColor u)
  have witnesses (k : Nat) : ∃ u, CW k u := by
    obtain ⟨c,hc⟩ := finite k
    let u := fun q => if c q then 1 else 0
    have eq : readColor u=c := by
      funext q
      cases v : c q <;> simp [readColor,u,v]
    exact ⟨u,fun q => by dsimp [u]; split <;> decide,eq ▸ hc⟩
  obtain ⟨u,diag⟩ := WindowCompact.diagonal_windows CW (fun _ => 1)
    (fun k _ _ h w => ⟨w.1,w.2.1,fun i hi => w.2.2 i (by omega)⟩)
    (fun _ _ w => w.1) witnesses
  let answer := readColor u
  have live (n k : Nat) : ∃ g, OK k g ∧ ∀ q, q<n → g q=answer q := by
    obtain ⟨v,hv,same⟩ := diag n k
    exact ⟨readColor v,hv.2,fun q hq => by simp [answer,readColor,same q hq]⟩
  refine ⟨answer, ?_, ?_⟩
  · intro q
    obtain ⟨g,hg,agree⟩ := live (q+1) 0
    rw [← agree q (by omega)]
    exact hg.1 q
  · intro i
    let n := start i+length i+D+2
    obtain ⟨g,hg,agree⟩ := live n (i+1)
    have loc (q : Nat) (hq : q<n) : g q=answer q := agree q hq
    have same (j : Nat) (hj : j<length i) :
        Survives g D (start i+1+j) ↔ Survives answer D (start i+1+j) := by
      have small {q x : Nat} (pos : 0<x) (upper : x<n) (div : q ∣ x) : g q=answer q :=
        loc q (by have := Nat.le_of_dvd pos div; omega)
      constructor <;> rintro ⟨red,blue⟩
      · exact ⟨fun q hp hd => (small (by omega) (by dsimp [n]; omega) hd).symm.trans (red q hp hd),
          fun q hp hd => (small (by omega) (by dsimp [n]; omega) hd).symm.trans (blue q hp hd)⟩
      · exact ⟨fun q hp hd => (small (by omega) (by dsimp [n]; omega) hd).trans (red q hp hd),
          fun q hp hd => (small (by omega) (by dsimp [n]; omega) hd).trans (blue q hp hd)⟩
    have he : survivorCount g D (start i) (length i) =
        survivorCount answer D (start i) (length i) := by
      unfold survivorCount ResidueGraft.windowCount
      congr 1
      apply List.filter_congr
      intro j hj
      simp [same j (List.mem_range.mp hj)]
    rw [← he]
    exact hg.2 i (by omega)

/-- Two countable families of finite colored-sieve tests suffice for an
infinite countermodel with quantitative bounds and a prescribed delay. -/
theorem graft_from_finite_color_quotas (m B D : Nat) (hm : 2≤m)
    (cutoff : graftPrefix m (m+1) ≤ B) (U G : Nat → Nat) (palette : Nat → Bool → Prop)
    (protect : ∀ c : Nat → Bool, (∀ q, palette q (c q)) →
      ∀ i, i≤m+1 → Survives c D (graftPrefix m i))
    (finite : ∀ k, ∃ c : Nat → Bool, (∀ q, palette q (c q)) ∧
      (∀ n, n<k → n+1 ≤ survivorCount c D B (U n)) ∧
      (∀ j, j<k → 1 ≤ survivorCount c D (B+j) (G (B+j)))) :
    ∃ a : Nat → Nat, a 0=2 ∧ a 1=3 ∧ (∀ n, a n<a (n+1)) ∧
      Admissibility.AdmissibleTail (fun i => a (i+1)) ∧
      (∀ k, 1≤k → k≤m+1 → d a k 0=1) ∧ d a (m+2) 0=2*m+3 ∧
      (∀ i, a (m+3+i) ≤ B+U i ∧
        a (m+3+i+1)-a (m+3+i) ≤ G (a (m+3+i))) := by
  let start (i : Nat) := if i%2=0 then B else B+i/2
  let len (i : Nat) := if i%2=0 then U (i/2) else G (B+i/2)
  let quota (i : Nat) := if i%2=0 then i/2+1 else 1
  have stages (k : Nat) : ∃ c : Nat → Bool, (∀ q, palette q (c q)) ∧
      ∀ i, i<k → quota i ≤ survivorCount c D (start i) (len i) := by
    obtain ⟨c,p,large,small⟩ := finite k
    refine ⟨c,p,?_⟩
    intro i hi
    by_cases e : i%2=0
    · simpa [quota,start,len,e] using large (i/2) (by omega)
    · simpa [quota,start,len,e] using small (i/2) (by omega)
  obtain ⟨c,valid,all⟩ := simultaneous_survivor_windows D palette start len quota stages
  have totals (n : Nat) : n+1 ≤ survivorCount c D B (U n) := by
    simpa [quota,start,len,show 2*n%2=0 by omega,show 2*n/2=n by omega] using all (2*n)
  have holes (x : Nat) (hx : B≤x) : 1 ≤ survivorCount c D x (G x) := by
    let j := x-B
    have z : (2*j+1)%2≠0 := by omega
    have e : (2*j+1)/2=j := by omega
    simpa [quota,start,len,z,e,show B+j=x by dsimp [j]; omega] using all (2*j+1)
  obtain ⟨t,join,inc,tailOK,bounds,_⟩ :=
    ResidueGraft.select_from_windows (Survives c D) B U G totals holes
  obtain ⟨a,ha,hb,mono,ad,good,bad,est⟩ := transfer_survivor_tail m hm c D
    (protect c valid) t (fun i => B+U i) (fun i => G (t i)) (by omega) inc tailOK bounds
  refine ⟨a,ha,hb,mono,ad,good,bad,?_⟩
  intro i
  have w := est i
  rw [w.1]
  exact ⟨by simpa [w.1] using w.2.1,by simpa [w.1] using w.2.2⟩

end Conjecture.ColorGraft
