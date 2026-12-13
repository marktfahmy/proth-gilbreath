import Conjecture.Obstructions
import Conjecture.Erosion

namespace Conjecture.TracePrescription

private theorem change (a b : Nat → Nat) (r i : Nat)
    (left : ∀ j, i ≤ j → j < i+r → a j=b j)
    (last : a (i+r)%2 ≠ b (i+r)%2) :
    d a r i%2 ≠ d b r i%2 := by
  induction r generalizing i with
  | zero => exact last
  | succ r ih =>
    have l := Obstruction.triangle_congr (a:=a) (b:=b) r i
      (fun j lo hi => left j lo (by omega))
    have h := ih (i+1) (fun j lo hi => left j (by omega) (by omega))
      (by rw [show i+1+r=i+(r+1) by omega]; exact last)
    rw [d,d,absDiff_bit,absDiff_bit,l]
    omega

/-- Observe a cell of any depth ending at each successive site.
The whole trace determines the word of adjacent choices, and all
binary traces occur. Unobserved sites can use depth zero. -/
theorem bijective (lo depth bit : Nat → Nat) (n : Nat)
    (fits : ∀ j, j < n → depth j ≤ j) (bits : ∀ j, j < n → bit j ≤ 1) :
    ∃ a : Nat → Nat, (∀ j, j < n → lo j ≤ a j ∧ a j ≤ lo j+1) ∧
      (∀ j, j < n → d a (depth j) (j-depth j)%2=bit j) ∧
      ∀ b : Nat → Nat, (∀ j, j < n → lo j ≤ b j ∧ b j ≤ lo j+1) →
        (∀ j, j < n → d b (depth j) (j-depth j)%2=bit j) →
        ∀ j, j < n → a j=b j := by
  induction n with
  | zero => exact ⟨lo,fun j h => by omega,fun j h => by omega,fun b _ _ j h => by omega⟩
  | succ n ih =>
    obtain ⟨a,box,trace,unique⟩ := ih (fun j h => fits j (by omega))
      (fun j h => bits j (by omega))
    let w := fun (v j : Nat) => if j=n then lo j+v else a j
    have d0 := fits n (by omega)
    have e : n-depth n+depth n=n := by omega
    have diff := change (w 0) (w 1) (depth n) (n-depth n)
      (fun j _ h => by simp [w,show j≠n by omega])
      (by rw [e]; simp [w]; omega)
    have exists_bit : ∃ v : Nat, v ≤ 1 ∧ d (w v) (depth n) (n-depth n)%2=bit n := by
      have := bits n (by omega)
      by_cases h : d (w 0) (depth n) (n-depth n)%2=bit n
      · exact ⟨0,by decide,h⟩
      · exact ⟨1,by decide,by omega⟩
    obtain ⟨v,hv,matchBit⟩ := exists_bit
    have here (j : Nat) (lt : j < n) : w v j=a j := ite_eq_right (by omega)
    refine ⟨w v,?_,?_,?_⟩
    · intro j h
      by_cases hj : j=n
      · subst j; dsimp [w]; rw [ite_eq_left rfl]; omega
      · rw [here j (by omega)]
        exact box j (by omega)
    · intro j h
      by_cases hj : j=n
      · subst j; exact matchBit
      · have f := fits j h
        rw [Obstruction.triangle_congr (a:=w v) (b:=a) (depth j) (j-depth j)
          (fun u _ hi => here u (by omega))]
        exact trace j (by omega)
    · intro b hbox test j hj
      have early (u : Nat) (lt : u < n) : w v u=b u :=
        (here u lt).trans (unique b (fun i h => hbox i (by omega))
          (fun i h => test i (by omega)) u lt)
      by_cases h : j=n
      · subst j
        apply Classical.byContradiction
        intro ne
        have last : w v n%2≠b n%2 := by
          have := hbox n (by omega)
          have eq : w v n=lo n+v := ite_eq_left rfl
          omega
        have det := change (w v) b (depth n) (n-depth n)
          (fun u _ hi => early u (by omega)) (by rwa [e])
        exact det (matchBit.trans (test n (by omega)).symm)
      · exact early j (by omega)


private theorem changeL (a b : Nat → Nat) (r i : Nat)
    (right : ∀ j, i < j → j ≤ i+r → a j=b j)
    (first : a i%2 ≠ b i%2) :
    d a r i%2 ≠ d b r i%2 := by
  induction r with
  | zero => exact first
  | succ r ih =>
    have e := Obstruction.triangle_congr (a:=a) (b:=b) r (i+1)
      (fun j lo hi => right j (by omega) (by omega))
    have h := ih (fun j lo hi => right j lo (by omega))
    rw [d,d,absDiff_bit,absDiff_bit,e]
    omega

/-- On any fixed output fiber, restriction to any consecutive r raw
positions is injective. The window is allowed at either edge. -/
theorem sliding (a b : Nat → Nat) (n r s : Nat) (loc : s+r ≤ n)
    (close : ∀ j, j < n → absDiff (a j) (b j) ≤ 1)
    (image : ∀ i, i+r < n → d a r i%2=d b r i%2)
    (seed : ∀ j, s ≤ j → j < s+r → a j=b j) :
    ∀ j, j < n → a j=b j := by
  have before (v : Nat) (len : v+r ≤ n)
      (run : ∀ j, v ≤ j → j < v+r → a j=b j) :
      ∀ j, j < v+r → a j=b j := by
    induction v with
    | zero => exact fun j h => run j (by omega) h
    | succ v ih =>
      have e : a v = b v := by
        apply Classical.byContradiction
        intro ne
        have h := close v (by omega)
        unfold absDiff at h
        exact changeL a b r v (fun j l u => run j l (by omega)) (by omega)
          (image v (by omega))
      intro j lt
      by_cases l : j < v+r
      · apply ih (by omega) _ j l
        intro u lo hi
        by_cases eq : u=v
        · rwa [eq]
        · exact run u (by omega) (by omega)
      · by_cases eq : j=v
        · rwa [eq]
        · exact run j (by omega) lt
  intro j hn
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases l : j < s+r
    · exact before s loc seed j l
    apply Classical.byContradiction
    intro ne
    have h := close j hn
    unfold absDiff at h
    have e : j-r+r=j := by omega
    exact change a b r (j-r) (fun u _ hi => ih u (by omega) (by omega))
      (by rw [e]; omega) (image _ (by omega))

end Conjecture.TracePrescription
