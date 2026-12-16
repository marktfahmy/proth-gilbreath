import Conjecture.MarkerSquares
import Conjecture.ResidueLock

namespace Conjecture.GridTest
open MeshContent RecordLoss GreedyFootprint

def col (a : Nat → Nat) (s L r : Nat) :=
  (pathColumn a s r + L - 1) / L

private theorem rounded (a : Nat → Nat) (s L r : Nat) (pos : 0 < L) :
    pathColumn a s r ≤ col a s L r * L ∧
    col a s L r * L < pathColumn a s r + L := by
  have z := Nat.mod_add_div (pathColumn a s r + L - 1) L
  have w := Nat.mod_lt (pathColumn a s r + L - 1) pos
  unfold col
  rw [Nat.mul_comm]
  omega

theorem grid (a : Nat → Nat) (s L n : Nat) (A : Nat → Nat → Nat)
    (pos : 0 < L) (fit : n*(3*L) ≤ s) (bad : 2 ≤ d a s 0)
    (step : ∀ k, k < n → ∀ i j, j ≤ i → i ≤ j+3 →
      j*L+L+k*(3*L)+L ≤ s →
      A k i ≤ A (k+1) j ∧
      (∀ q, 2 ≤ q →
        (∀ t b, t < L → b < L → q ∣ d a (k*(3*L)+t) (j*L+b)) →
        A k i + 1 ≤ A (k+1) j)) :
    n + value a s (n*(3*L)) ≤ value a s 0 + A n (col a s L (n*(3*L))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul] at fit ⊢
    let u := n*(3*L)
    let v := u+3*L
    have uv : u ≤ v := Nat.le_add_right _ _
    have vs : v ≤ s := fit
    have prior := ih (show u ≤ s by omega)
      (fun k hk => step k (by omega))
    change n + value a s u ≤ value a s 0 + A n (col a s L u) at prior
    have h := leaf_bounds (d a u) (v-u) (pathColumn a s v)
    rw [← d_restart, show u+(v-u)=v by omega, ← path_restart a s u v uv vs] at h
    have p := rounded a s L u pos
    have w := rounded a s L v pos
    have size := pathColumn_fit a s v
    have ij : col a s L v ≤ col a s L u :=
      Nat.div_le_div_right (by omega)
    have ji : col a s L u ≤ col a s L v + 3 := by
      apply Nat.lt_succ_iff.mp
      apply Nat.lt_of_mul_lt_mul_right (a := L)
      rw [Nat.succ_mul, Nat.add_mul]
      unfold v at *
      omega
    have st := step n (by omega) _ _ ij ji (by change col a s L v*L+L+u+L ≤ s; unfold v at *; omega)
    have down : value a s v ≤ value a s u := h.2.2
    have pay : A n (col a s L u) + 1 + value a s v ≤
        A (n+1) (col a s L v) + value a s u := by
      by_cases flat : value a s u = value a s v
      · have top := (leaf_bounds (d a v) (s-v) 0).2.2
        rw [← d_restart, show v+(s-v)=s by omega] at top
        have lo : 2 ≤ value a s v := Nat.le_trans bad top
        have base (j : Nat) (l : pathColumn a s v ≤ j)
            (r : j ≤ pathColumn a s v + (v-u)) : value a s v ∣ d a u j := by
          have eq : d a u (leaf (d a u) (v-u) (pathColumn a s v)) =
              d (d a u) (v-u) (pathColumn a s v) := by
            rw [← path_restart a s u v uv vs, ← d_restart, show u+(v-u)=v by omega]
            exact flat
          have z := lossless_divides _ _ _ eq j l r
          rw [← d_restart, show u+(v-u)=v by omega] at z
          exact z
        have rect : ∀ t b, t < L → b < L →
            value a s v ∣ d a (u+t) (col a s L v*L+b) := by
          intro t b ht hb
          have span : v-u = 3*L := by unfold v; omega
          cases t with
          | zero => exact base _ (by omega) (by omega)
          | succ t =>
            rw [show u+(t+1)=u+1+t by omega]
            apply ResidueLock.triangle _ _ _ _ _ 0
            intro j jl jr
            exact Nat.mod_eq_zero_of_dvd (base j (by omega) (by omega))
        have gain := st.2 _ lo rect
        omega
      · omega
    change n+1 + value a s v ≤ value a s 0 + A (n+1) (col a s L v)
    omega

end Conjecture.GridTest
