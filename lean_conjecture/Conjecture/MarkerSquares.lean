import Conjecture.MeshContent

namespace Conjecture.MarkerSquares
open MeshContent RecordLoss GreedyFootprint RootLyapunov

private theorem decreases (a : Nat → Nat) (S u v : Nat) (uv : u ≤ v) (vs : v ≤ S) :
    value a S v ≤ value a S u := by
  have h := (leaf_bounds (d a u) (v-u) (pathColumn a S v)).2.2
  rw [← d_restart, show u+(v-u)=v by omega, ← path_restart a S u v uv vs] at h
  exact h

/-- A constant interval on the selected path forces a divisible rectangle
on the prescribed spatial grid. Width and height may differ. -/
theorem rectangle (a : Nat → Nat) (S u v W B : Nat) (pos : 0 < W)
    (room : u+B+2*W ≤ v) (fit : v ≤ S) (eq : value a S u = value a S v) :
    ∃ j, j*W + W + u+B ≤ S ∧
      ∀ t i, t < B → i < W → value a S v ∣ d a (u+t) (j*W+i) := by
  let p := pathColumn a S v
  let j := (p+W-1)/W
  have div := Nat.mod_add_div (p+W-1) W
  have rem := Nat.mod_lt (p+W-1) pos
  have pj : p ≤ j*W ∧ j*W < p+W := by
    rw [Nat.mul_comm j]
    dsimp [j]
    omega
  have ps : p ≤ S-v := pathColumn_fit a S v
  refine ⟨j, by omega, ?_⟩
  intro t i ht hi
  have mid : value a S (u+t) = value a S v :=
    Nat.le_antisymm (Nat.le_trans (decreases a S u (u+t) (by omega) (by omega)) (Nat.le_of_eq eq))
      (decreases a S (u+t) v (by omega) fit)
  have tip : d (d a (u+t)) (v-(u+t)) p = value a S v := by
    rw [← d_restart, show u+t+(v-(u+t))=v by omega]
    rfl
  have same : d a (u+t) (leaf (d a (u+t)) (v-(u+t)) p) = d (d a (u+t)) (v-(u+t)) p := by
    rw [tip, show p=pathColumn a S v by rfl, ← path_restart a S (u+t) v (by omega) fit]
    exact mid
  have h := lossless_divides (d a (u+t)) (v-(u+t)) p same (j*W+i) (by omega) (by omega)
  rwa [tip] at h

/-- Total loss plus the cost on distinct time bands covers every step.
Each bad band can use any aligned spatial rectangle in that band. -/
theorem census (a : Nat → Nat) (S W B n D Q : Nat) (r e : Nat → Nat)
    (pos : 0 < W) (order : ∀ k, k < n → r k+B+2*W ≤ r (k+1))
    (fit : r n ≤ S) (bad : Q ≤ d a S 0)
    (charge : ∀ k, k < n → ∀ j, j*W+W+r k+B ≤ S → ∀ q, Q ≤ q →
      (∀ t i, t < B → i < W → q ∣ d a (r k+t) (j*W+i)) → D ≤ e k) :
    D*(n+d a S 0) ≤ D*value a S (r 0) + sumRange e 0 n := by
  have top : value a S S = d a S 0 := by
    unfold value
    rw [show pathColumn a S S = 0 by have := pathColumn_fit a S S; omega]
  have aux : D*(n+value a S (r n)) ≤ D*value a S (r 0)+sumRange e 0 n := by
    induction n with
    | zero => simp [sumRange]
    | succ n ih =>
      have step := order n (by omega)
      have prev := ih (fun k hk => order k (by omega)) (by omega)
        (fun k hk => charge k (by omega))
      rw [sumRange,Nat.zero_add]
      have decr := decreases a S (r n) (r (n+1)) (by omega) fit
      by_cases eq : value a S (r n) = value a S (r (n+1))
      · obtain ⟨j,hj,all⟩ := rectangle a S (r n) (r (n+1)) W B pos step fit eq
        have low := decreases a S (r (n+1)) S fit (by omega)
        have cost := charge n (by omega) j hj _ (by omega) all
        rw [show n+1+value a S (r (n+1))=n+value a S (r n)+1 by omega, Nat.mul_succ]
        omega
      · exact Nat.le_trans (Nat.mul_le_mul_left D
          (show n+1+value a S (r (n+1)) ≤ n+value a S (r n) by omega)) (by omega)
  have low := decreases a S (r n) S fit (by omega)
  exact Nat.le_trans (Nat.mul_le_mul_left D (Nat.add_le_add_left (by omega) n)) aux


private theorem vanishes (f : Nat → Nat) (n : Nat) (z : ∀ k, k < n → f k = 0) :
    sumRange f 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumRange, ih (fun k hk => z k (by omega)), Nat.zero_add, Nat.zero_add, z n (by omega)]

private theorem single (f : Nat → Nat) (j n : Nat) (hj : j < n) :
    f j ≤ sumRange f 0 n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumRange,Nat.zero_add]
    by_cases h : j = n
    · rw [h]; omega
    have := ih (by omega)
    omega

def count (a mark : Nat → Nat) (W B u j : Nat) :=
  sumRange (fun t => sumRange (fun i => mark (d a (u+t) (j*W+i))) 0 W) 0 B

def deficit (a mark : Nat → Nat) (W B J target u : Nat) :=
  sumRange (fun j => (target-count a mark W B u j)^2) 0 J

/-- A single total of squared shortfalls works for every boundary endpoint
whose path passes all the tested bands, up to the last spatial grid site. -/
theorem small_tip (a mark : Nat → Nat) (S W B J n Q H target : Nat) (r : Nat → Nat)
    (pos : 0 < W) (order : ∀ k, k < n → r k+B+2*W ≤ r (k+1))
    (fit : r n ≤ S) (width : S < J*W) (cap : value a S (r 0) ≤ H)
    (skip : ∀ q x, Q ≤ q → q ∣ x → mark x = 0)
    (budget : target^2*H + sumRange (fun k => deficit a mark W B J target (r k)) 0 n <
      target^2*n) : d a S 0 < Q := by
  apply Nat.lt_of_not_ge
  intro bad
  let e := fun k => deficit a mark W B J target (r k)
  have cost : ∀ k, k < n → ∀ j, j*W+W+r k+B ≤ S → ∀ q, Q ≤ q →
      (∀ t i, t < B → i < W → q ∣ d a (r k+t) (j*W+i)) → target^2 ≤ e k := by
    intro k hk j fitj q hq div
    have hj : j < J := by
      apply Classical.byContradiction
      intro ge
      have := Nat.mul_le_mul_right W (show J ≤ j by omega)
      omega
    have empty : count a mark W B (r k) j = 0 := by
      apply vanishes
      intro t ht
      apply vanishes
      exact fun i hi => skip q _ hq (div t i ht hi)
    have h := single (fun l => (target-count a mark W B (r k) l)^2) j J hj
    rw [empty, Nat.sub_zero] at h
    exact h
  have h := census a S W B n (target^2) Q r e pos order fit bad cost
  have left := Nat.mul_le_mul_left (target^2) (Nat.le_add_right n (d a S 0))
  have right := Nat.mul_le_mul_left (target^2) cap
  unfold e at h
  omega


end Conjecture.MarkerSquares
