import Conjecture.GridTest
import Conjecture.OddSegmentMass

namespace Conjecture.DivisorGrid
open MeshContent RecordLoss GreedyFootprint RootLyapunov RankObstructions

theorem down (a : Nat → Nat) (s u v : Nat) (uv : u ≤ v) (vs : v ≤ s) :
    value a s v ≤ value a s u := by
  have h := (leaf_bounds (d a u) (v-u) (pathColumn a s v)).2.2
  rw [← d_restart, show u+(v-u)=v by omega, ← path_restart a s u v uv vs] at h
  exact h

theorem rounded (p W : Nat) (pos : 0 < W) :
    p ≤ ((p+W-1)/W)*W ∧ ((p+W-1)/W)*W < p+W := by
  have h := Nat.mod_add_div (p+W-1) W
  have r := Nat.mod_lt (p+W-1) pos
  rw [Nat.mul_comm]
  omega

/-- The square location is fixed by the endpoint column, at any scale. -/
theorem flat_rectangle (a : Nat → Nat) (s u v W B : Nat)
    (pos : 0 < W) (room : u+B+2*W ≤ v) (fit : v ≤ s)
    (flat : value a s u = value a s v) :
    let j := GridTest.col a s W v
    j*W+W+u+B ≤ s ∧
    ∀ t b, t < B → b < W → value a s v ∣ d a (u+t) (j*W+b) := by
  dsimp only
  have rnd := rounded (pathColumn a s v) W pos
  change pathColumn a s v ≤ GridTest.col a s W v*W ∧
    GridTest.col a s W v*W < pathColumn a s v+W at rnd
  have pf := pathColumn_fit a s v
  refine ⟨by omega, ?_⟩
  intro t b ht hb
  have mid : value a s (u+t) = value a s v :=
    Nat.le_antisymm (Nat.le_trans (down a s u (u+t) (by omega) (by omega)) (Nat.le_of_eq flat))
      (down a s (u+t) v (by omega) fit)
  have tip : d (d a (u+t)) (v-(u+t)) (pathColumn a s v) = value a s v := by
    rw [← d_restart, show u+t+(v-(u+t))=v by omega]
    rfl
  have eq : d a (u+t) (leaf (d a (u+t)) (v-(u+t)) (pathColumn a s v)) =
      d (d a (u+t)) (v-(u+t)) (pathColumn a s v) := by
    rw [tip, ← path_restart a s (u+t) v (by omega) fit]
    exact mid
  have h := lossless_divides _ _ _ eq (GridTest.col a s W v*W+b) (by omega) (by omega)
  rwa [tip] at h

/-- A certificate can track exact heights and columns at varying scales.
Its flat transition tests the exact surviving divisor. -/
theorem state_certificate (a : Nat → Nat) (s n : Nat) (r W B : Nat → Nat)
    (C : Nat → Nat → Nat → Prop)
    (fit : r n ≤ s)
    (room : ∀ k, k < n → r k+B k+2*W k ≤ r (k+1))
    (pos : ∀ k, k < n → 0 < W k)
    (start : C 0 (pathColumn a s (r 0)) (value a s (r 0)))
    (step : ∀ k, k < n → ∀ p q p' q',
      C k p q → p' ≤ p → p ≤ p'+(r (k+1)-r k) → q' ≤ q →
      (q'=q → ∀ t b, t < B k → b < W k →
        q' ∣ d a (r k+t) (((p'+W k-1)/W k)*W k+b)) →
      C (k+1) p' q') :
    C n (pathColumn a s (r n)) (value a s (r n)) := by
  induction n with
  | zero => exact start
  | succ n ih =>
    have rm := room n (by omega)
    have old := ih (by omega) (fun k hk => room k (by omega))
      (fun k hk => pos k (by omega)) (fun k hk => step k (by omega))
    have bounds := leaf_bounds (d a (r n)) (r (n+1)-r n) (pathColumn a s (r (n+1)))
    rw [← d_restart, show r n+(r (n+1)-r n)=r (n+1) by omega,
      ← path_restart a s (r n) (r (n+1)) (by omega) fit] at bounds
    apply step n (by omega) _ _ _ _ old bounds.1 bounds.2.1 bounds.2.2
    intro eq
    exact (flat_rectangle a s (r n) (r (n+1)) (W n) (B n)
      (pos n (by omega)) rm fit eq.symm).2

/-- One constant stretch has one divisor across every contained square. -/
theorem stretch_divisor (a : Nat → Nat) (s u v : Nat)
    (_uv : u ≤ v) (fit : v ≤ s) (flat : value a s u = value a s v)
    (b e W B : Nat) (ub : u ≤ b) (ev : e ≤ v) (pos : 0 < W)
    (room : b+B+2*W ≤ e) :
    ∀ t i, t < B → i < W →
      value a s v ∣ d a (b+t) (GridTest.col a s W e*W+i) := by
  have mid : value a s b = value a s e := by
    have h1 := down a s u b ub (by omega)
    have h2 := down a s b e (by omega) (by omega)
    have h3 := down a s e v ev fit
    omega
  have same : value a s e = value a s v := by
    have h1 := down a s u e (by omega) (by omega)
    have h2 := down a s e v ev fit
    omega
  rw [← same]
  exact (flat_rectangle a s b e W B pos room (by omega) mid).2

/-- Odd mass forces one odd prime shared by all squares in a flat stretch.
The prime is chosen once, before the square location and scale. -/
theorem odd_stretch_prime (a : Nat → Nat) (s u k : Nat)
    (fit : u+k ≤ s) (high : 2 ≤ value a s (u+k))
    (mass : 0 < ones a u (pathColumn a s (u+k)) (k+1))
    (flat : value a s u = value a s (u+k)) :
    ∃ p, IsPrime p ∧ 2 < p ∧ p ∣ value a s (u+k) ∧
      ∀ b e W B, u ≤ b → e ≤ u+k → 0 < W → b+B+2*W ≤ e →
        ∀ t i, t < B → i < W →
          p ∣ d a (b+t) (GridTest.col a s W e*W+i) := by
  have paid := OddSegmentMass.paid_of_equal a s u k fit mass flat.symm
  have odd : value a s (u+k)%2=1 := by
    rw [← flat]
    exact paid.2.1
  obtain ⟨p, prime, div⟩ := prime_divisor_exists _ high
  have ne : p ≠ 2 := by
    intro eq
    have h := Nat.mod_eq_zero_of_dvd (eq ▸ div)
    omega
  refine ⟨p,prime,by have := prime.1; omega,div,?_⟩
  intro b e W B ub ev pos room t i ht hi
  exact Nat.dvd_trans div
    (stretch_divisor a s u (u+k) (by omega) fit flat b e W B ub ev pos room t i ht hi)

/-- At each spatial column only the largest reachable height is needed.
A smaller actual height fits under the one-unit drop of this ceiling. -/
theorem ceiling_certificate (a : Nat → Nat) (s n : Nat) (r W B : Nat → Nat)
    (M : Nat → Nat → Nat) (fit : r n ≤ s)
    (room : ∀ k, k < n → r k+B k+2*W k ≤ r (k+1))
    (pos : ∀ k, k < n → 0 < W k)
    (start : value a s (r 0) ≤ M 0 (pathColumn a s (r 0)))
    (step : ∀ k, k < n → ∀ p p', p' ≤ p → p ≤ p'+(r (k+1)-r k) →
      M k p - 1 ≤ M (k+1) p' ∧
      ((∀ t b, t < B k → b < W k →
        M k p ∣ d a (r k+t) (((p'+W k-1)/W k)*W k+b)) →
        M k p ≤ M (k+1) p')) :
    value a s (r n) ≤ M n (pathColumn a s (r n)) := by
  apply state_certificate a s n r W B (fun k p q => q ≤ M k p) fit room pos start
  intro k hk p q p' q' bound left right lower flat
  have st := step k hk p p' left right
  by_cases strict : q' < M k p
  · omega
  · have same : q' = M k p := by omega
    have eq : q'=q := by omega
    have div := flat eq
    rw [same] at div
    have := st.2 div
    omega

/-- Any necessary test for a flat height permits the same scalar merge.
The test may combine divisibility, odd mass, and several scales. -/
theorem max_height_step (q q' H : Nat) (P : Nat → Prop) [DecidablePred P]
    (lower : q' ≤ q) (cap : q ≤ H) (flat : q'=q → P q) :
    q' ≤ if P H then H else H-1 := by
  split
  · omega
  · rename_i reject
    by_cases eq : q'=H
    · have same : q=H := by omega
      have := flat (by omega)
      exact False.elim (reject (same ▸ this))
    · omega

end Conjecture.DivisorGrid
