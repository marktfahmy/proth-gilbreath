import Conjecture.RootLyapunov

namespace Conjecture.StraightSources
open RootLyapunov

/-- A positive column that keeps taking its left parent. A zero sibling
is allowed. This definition also applies above an arbitrary cut. -/
def Vertical (a : Nat → Nat) (n i : Nat) : Prop :=
  0 < d a n i ∧ ∀ t, t < n → d a (t+1) i + d a t (i+1) = d a t i

private theorem decreasing {a : Nat → Nat} {n i : Nat} (v : Vertical a n i)
    {s t : Nat} (le : s ≤ t) (fit : t ≤ n) : d a t i ≤ d a s i := by
  induction t with
  | zero => rw [show s=0 by omega]; exact Nat.le_refl _
  | succ t ih =>
    by_cases endpt : s=t+1
    · rw [endpt]; exact Nat.le_refl _
    have prev := ih (by omega) (by omega)
    have := v.2 t fit
    omega

private theorem budget {a : Nat → Nat} {n i : Nat} (v : Vertical a n i)
    (t B : Nat) (fit : t+B ≤ n) :
    sumRange (fun r => d a r (i+1)) t B + d a (t+B) i = d a t i := by
  induction B with
  | zero => simp [sumRange]
  | succ B ih =>
    rw [sumRange, ← Nat.add_assoc t]
    have := v.2 (t+B) (by omega)
    have := ih (by omega)
    omega

/-- Sum the temporal costs across a spatial separation. -/
theorem propagated {a : Nat → Nat} {n i : Nat} (v : Vertical a n i)
    (k t B : Nat) (fit : t+B+k ≤ n) :
    sumRange (fun r => d a r (i+1+k)) t B ≤ 2^k * d a t i := by
  induction k generalizing t with
  | zero =>
    have := budget v t B (by omega)
    simp only [Nat.pow_zero, Nat.one_mul, Nat.add_zero]
    omega
  | succ k ih =>
    let j := i+1+k
    have cost (r : Nat) : d a r (j+1) ≤ d a r j + d a (r+1) j := by
      rw [d]; unfold absDiff; omega
    have bb := sumRange_mono (fun r => d a r (j+1)) (fun r => d a r j + d a (r+1) j) t B (fun l _ => cost (t+l))
    rw [sumRange_add] at bb
    have shift (m : Nat) :
        sumRange (fun r => d a (r+1) j) t m = sumRange (fun r => d a r j) (t+1) m := by
      induction m with
      | zero => rfl
      | succ m prev => simp only [sumRange, prev, show t+m+1=t+1+m by omega]
    rw [shift] at bb
    have a1 := ih t (by omega)
    have a2 := Nat.le_trans (ih (t+1) (by omega))
      (Nat.mul_le_mul_left _ (decreasing v (by omega : t ≤ t+1) (by omega)))
    apply Nat.le_trans bb
    rw [Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm 2 (d a t i), ← Nat.mul_assoc,Nat.mul_two]
    exact Nat.add_le_add a1 a2

theorem pair {a : Nat → Nat} {n i j : Nat}
    (u : Vertical a n i) (v : Vertical a n j) (ij : i < j)
    (t B : Nat) (fit : t+B+(j-i-1) ≤ n) :
    B * d a (t+B) j ≤ 2^(j-i-1) * d a t i := by
  have h := propagated u (j-i-1) t B fit
  rw [show i+1+(j-i-1)=j by omega] at h
  apply Nat.le_trans _ h
  have aux (k : Nat) (hk : k ≤ B) :
      k * d a (t+B) j ≤ sumRange (fun r => d a r j) t k := by
    induction k with
    | zero => simp [sumRange]
    | succ k ih =>
      rw [Nat.succ_mul,sumRange]
      exact Nat.add_le_add (ih (by omega)) (decreasing v (by omega) (by omega))
  exact aux B (by omega)

/-- A row with many nearby vertical sources predicts the rightmost
source to exponential precision. Distances are paid only once. -/
theorem predict {a p : Nat → Nat} (n m B U : Nat)
    (verts : ∀ k, k ≤ m → Vertical a n (p k))
    (order : ∀ k, k < m → p k < p (k+1))
    (room : m*B + (p m - p 0) ≤ n) (late : m*B ≤ U) (fit : U ≤ n) :
    0 < d a U (p m) ∧ B^m * d a U (p m) ≤ 2^(p m - p 0) * a (p 0) := by
  have last := verts m (by omega)
  have lt (x y : Nat) (h : x ≤ y) (le : y ≤ m) : p x ≤ p y := by
    induction y with
    | zero => rw [show x=0 by omega]; exact Nat.le_refl _
    | succ y ih =>
      by_cases eq : x=y+1
      · rw [eq]; exact Nat.le_refl _
      have := ih (by omega) (by omega)
      have := order y le
      omega
  have aux (k : Nat) (hk : k ≤ m) :
      B^k * d a (k*B) (p k) ≤ 2^(p k - p 0) * a (p 0) := by
    induction k with
    | zero => simp [d]
    | succ k ih =>
      have pk := order k hk
      have lo := lt 0 k (by omega) (by omega)
      have hi := lt (k+1) m hk (by omega)
      have scale := Nat.mul_le_mul_right B hk
      rw [Nat.succ_mul] at scale
      have one := pair (verts k (by omega)) (verts (k+1) hk) pk (k*B) B (by omega)
      rw [Nat.pow_succ,Nat.succ_mul,Nat.mul_assoc]
      apply Nat.le_trans (Nat.mul_le_mul_left _ one)
      rw [Nat.mul_left_comm]
      apply Nat.le_trans (Nat.mul_le_mul_left _ (ih (by omega)))
      rw [← Nat.mul_assoc, ← Nat.pow_add]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
  exact ⟨Nat.lt_of_lt_of_le last.1 (decreasing last fit (by omega)),
    Nat.le_trans (Nat.mul_le_mul_left _ (decreasing last late fit)) (aux m (by omega))⟩

end Conjecture.StraightSources
