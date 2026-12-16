import Conjecture.DivisorGrid
import Conjecture.DeepBlockEntropy

namespace Conjecture.GridExposure
open MeshContent RecordLoss GreedyFootprint RootLyapunov

/-- Divisibility throughout a cone follows from its base. -/
theorem cone_dvd (a : Nat → Nat) (q t x m : Nat)
    (base : ∀ j, j ≤ m → q ∣ d a t (x+j)) :
    ∀ r i, r+i ≤ m → q ∣ d a (t+r) (x+i) := by
  intro r
  induction r with
  | zero => exact fun i hi => base i (by omega)
  | succ r ih =>
    intro i hi
    have l := ih i (by omega)
    have h := ih (i+1) (by omega)
    change q ∣ absDiff (d a (t+r) (x+i)) (d a (t+r) (x+i+1))
    exact Nat.dvd_add (Nat.dvd_sub l h) (Nat.dvd_sub h l)

/-- A rectangle is divisible precisely when its entire base span is.
Only its bottom edge and right edge are needed for recovery. -/
theorem rectangle_iff_base (a : Nat → Nat) (q t x W B : Nat)
    (wp : 0 < W) (bp : 0 < B) :
    (∀ r i, r < B → i < W → q ∣ d a (t+r) (x+i)) ↔
      (∀ j, j < W+B-1 → q ∣ d a t (x+j)) := by
  constructor
  · intro rect j hj
    by_cases left : j < W
    · exact rect 0 j bp left
    · have edge := RunBirth.horizontal a q (x+(W-1)) t (B-1)
        (fun r hr => by
          have h := rect r (W-1) (by omega) (by omega)
          exact h)
      have h := edge (j-(W-1)) (by omega)
      rwa [show x+(W-1)+(j-(W-1))=x+j by omega] at h
  · intro base r i hr hi
    exact cone_dvd a q t x (W+B-2) (fun j hj => base j (by omega)) r i (by omega)

/-- A square gives exactly 2L-1 successive divisible tests. -/
theorem square_iff_base (a : Nat → Nat) (q t x L : Nat) (pos : 0 < L) :
    (∀ r i, r < L → i < L → q ∣ d a (t+r) (x+i)) ↔
      (∀ j, j < 2*L-1 → q ∣ d a t (x+j)) := by
  simpa [show L+L=2*L by omega] using rectangle_iff_base a q t x L L pos pos

/-- Left endpoint folds depend only on the fixed entries to their right. -/
def leftNeighbors (a : Nat → Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | t+1, i => leftNeighbors a t i ++ [d a t (i+1)]

theorem leftNeighbors_length (a : Nat → Nat) (t i : Nat) :
    (leftNeighbors a t i).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [leftNeighbors, ih]

/-- A fresh left endpoint has the same fold form as a fresh right endpoint. -/
theorem difference_eq_leftFold {a b : Nat → Nat} (t i : Nat)
    (same : ∀ j, i < j → j ≤ i+t → b j=a j) :
    d b t i = endpointFold (leftNeighbors a t i) (b i) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [d, ih (fun j l r => same j l (by omega)),
      fixed_cone_value t (i+1) (fun j l r => same j (by omega) (by omega))]
    simp only [leftNeighbors, endpointFold_append, endpointFold]
    unfold absDiff
    omega

/-- Multiples of a nonunit cannot contain two consecutive values. -/
theorem multiples_antiAdjacent (q : Nat) (high : 2 ≤ q) :
    DeepBlockEntropy.AntiAdjacent (fun y => q ∣ y) := by
  intro a b ha hb eq
  have div : q ∣ absDiff a b := Nat.dvd_add (Nat.dvd_sub ha hb) (Nat.dvd_sub hb ha)
  rw [eq] at div
  have := Nat.le_of_dvd (by decide : 0 < 1) div
  omega

/-- Either orientation pays an anti-adjacent test at its fresh raw endpoint. -/
theorem fold_multiples_not_adjacent (q : Nat) (high : 2 ≤ q) (cs : List Nat) (x : Nat) :
    ¬ (q ∣ endpointFold cs x ∧ q ∣ endpointFold cs (x+1)) := by
  intro both
  exact multiples_antiAdjacent q high _ _ both.1 both.2
    (DeepBlockEntropy.endpointFold_succ_absDiff_eq_one cs x)

/-- A row segment is partitioned by the left and right additions to its core. -/
theorem tests_split (a : Nat → Nat) (q u x l r : Nat) :
    (∀ j, j < l+r → q ∣ d a u (x+j)) ↔
      (∀ j, j < l → q ∣ d a u (x+j)) ∧
      (∀ j, j < r → q ∣ d a u (x+l+j)) := by
  constructor
  · intro h
    exact ⟨fun j hj => h j (by omega), fun j hj => by
      have z := h (l+j) (by omega)
      simpa only [Nat.add_assoc] using z⟩
  · rintro ⟨left,right⟩ j hj
    by_cases h : j < l
    · exact left j h
    · have z := right (j-l) (by omega)
      rwa [show x+l+(j-l)=x+j by omega] at z

/-- The prior raw support is a contiguous core of the next flat stretch.
Its left and right extension counts sum to the number of new tested sites. -/
theorem stretch_core (x y u v : Nat) (uv : u ≤ v) (left : x ≤ y)
    (right : y+u ≤ x+v+1) :
    let l := y-x
    let r := x+v+1-(y+u)
    x+l=y ∧ y+u+r=x+v+1 ∧ l+r=v-u+1 := by
  dsimp only
  omega

/-- Geometry of successive selected path supports, in physical coordinates. -/
theorem path_stretch_core (a : Nat → Nat) (s u v : Nat)
    (up : 0 < u) (uv : u ≤ v) (fit : v ≤ s) :
    let x := pathColumn a s v
    let y := pathColumn a s (u-1)
    x ≤ y ∧ y+u ≤ x+v+1 := by
  have h := leaf_bounds (d a (u-1)) (v-(u-1)) (pathColumn a s v)
  rw [← path_restart a s (u-1) v (by omega) fit] at h
  dsimp only
  omega

/-- A grid support contains a t-site core containing the preceding support.
The extra 2L-1 endpoints are therefore all fresh outside that core. -/
theorem square_core (x y t L : Nat) (pos : 0 < L) (deep : 3*L ≤ t)
    (left : x ≤ y) (right : y ≤ x+3*L) :
    let c := min y (x+2*L-1)
    x ≤ c ∧ c ≤ y ∧ c+t ≤ x+t+2*L-1 ∧
      y+(t-L-1) ≤ c+t ∧ (c-x)+(x+t+2*L-1-(c+t))=2*L-1 := by
  dsimp only
  rw [Nat.min_def]
  split <;> omega

/-- Adjacency of the raw left endpoint survives every fold. -/
theorem left_endpoint_adjacent (a b : Nat → Nat) (t i : Nat)
    (same : ∀ j, i < j → j ≤ i+t → b j=a j) (last : b i=a i+1) :
    absDiff (d a t i) (d b t i)=1 := by
  rw [difference_eq_leftFold (a:=a) (b:=a) t i (fun _ _ _ => rfl),
    difference_eq_leftFold (a:=a) (b:=b) t i same, last]
  exact DeepBlockEntropy.endpointFold_succ_absDiff_eq_one _ _

/-- Adjacency of the raw right endpoint survives every fold. -/
theorem right_endpoint_adjacent (a b : Nat → Nat) (t i : Nat)
    (same : ∀ j, i ≤ j → j < i+t → b j=a j) (last : b (i+t)=a (i+t)+1) :
    absDiff (d a t i) (d b t i)=1 := by
  rw [difference_eq_endpointFold (a:=a) (b:=a) t i (fun _ _ _ => rfl),
    difference_eq_endpointFold (a:=a) (b:=b) t i same, last]
  exact DeepBlockEntropy.endpointFold_succ_absDiff_eq_one _ _

/-- Uniform consecutive endpoint inputs pay the same bound at every depth. -/
theorem multiples_filter_count (G q : Nat) (high : 2 ≤ q) (cs : List Nat) :
    ((List.range G).filter (fun j => decide (q ∣ endpointFold cs (j+1)))).length ≤
      (G+1)/2 :=
  DeepBlockEntropy.antiAdjacent_filter_count G (fun y => q ∣ y)
    (multiples_antiAdjacent q high) cs

/-- Expose the left additions in reverse order, then the right additions.
These are exactly all the constraints in the successive divisible row span. -/
theorem two_sided_tests (a : Nat → Nat) (q u x l r : Nat) :
    (∀ j, j < l+r → q ∣ d a u (x+j)) ↔
      (∀ j, j < l → q ∣ d a u (x+l-1-j)) ∧
      (∀ j, j < r → q ∣ d a u (x+l+j)) := by
  rw [tests_split]
  constructor
  · rintro ⟨left,right⟩
    refine ⟨?_,right⟩
    intro j hj
    have h := left (l-1-j) (by omega)
    rwa [show x+(l-1-j)=x+l-1-j by omega] at h
  · rintro ⟨left,right⟩
    refine ⟨?_,right⟩
    intro j hj
    have h := left (l-1-j) (by omega)
    rwa [show x+l-1-(l-1-j)=x+j by omega] at h

/-- Fixed entries in a fresh left fold lie in the interval already revealed. -/
theorem left_step_window (u x l j b : Nat) (jl : j < l)
    (low : x+l-1-j < b) (high : b ≤ x+l-1-j+u) :
    x+l-j ≤ b ∧ b < x+l+u := by omega

/-- Fixed entries in a fresh right fold lie in the interval already revealed. -/
theorem right_step_window (u x l j b : Nat)
    (low : x+l+j ≤ b) (high : b < x+l+j+u) :
    x ≤ b ∧ b < x+l+u+j := by omega

end Conjecture.GridExposure
