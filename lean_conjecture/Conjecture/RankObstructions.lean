import Conjecture.AdaptivePersistence
import Conjecture.Residues

namespace Conjecture.RankObstructions

open RootLyapunov Persistence GreedyFootprint

/-- Finite input to the rank argument. The analytic period exclusion
and any upper bound on the raw gaps are explicit hypotheses. -/
theorem failure_budget (s N D H : Nat) (M L w : Nat → Nat)
    (fit : s ≤ N) (cut : D ≤ s+1) (cap : ∀ j, j ≤ N → h1 j ≤ H)
    (mx : Maxima h1 M 0 N)
    (rank : ∀ P, 1 ≤ P → P ≤ 2*D → ¬ SublinearCap.HasPrimeColorPeriod (s+2) P)
    (unit : ∀ r, r < D → w r ≤ 1)
    (miss : ∀ r, r < D → 0 < w r → ∀ j, j+r+L (M r) ≤ N →
        ¬ Survives h1 r j (L (M r)) (M r))
    (bad : 2 ≤ h s 0) :
    sumRange w 0 D ≤ sumRange L 3 (H-2) := by
  rw [show H-2=H+1-3 by omega]
  apply maximum_budget h1 M L w 0 N D 3 H mx (by omega) _ unit
    (fun r hr p j _ hj => miss r hr p j (by omega))
  intro r hr _
  obtain ⟨upper,j,_,ju,eq⟩ := mx r (by omega)
  have hi := cone_cap h1 r j H (fun k _ u => cap k (by omega))
  constructor
  · apply Nat.le_of_not_gt
    intro small
    have safe := SublinearCap.halfRoot_le_one_of_noPeriod r s (by omega)
      (fun k hk => Nat.le_trans (upper k (by omega) (by omega)) (by omega))
      (fun P a b => rank P a (by omega))
    omega
  · omega

/-- A list of dyadic jumps can represent the set bits of the remaining depth. -/
def jumps : List Nat → Nat
  | [] => 0
  | m::ms => 2^m + jumps ms

def ones (a : Nat → Nat) (r i n : Nat) :=
  sumRange (fun j => d a r j % 2) i n

private theorem cat (f : Nat → Nat) (a b c : Nat) :
    sumRange f a (b+c) = sumRange f a b + sumRange f (a+b) c := by
  induction c with
  | zero => simp [sumRange]
  | succ c ih =>
    rw [Nat.add_succ, sumRange, ih]
    conv => rhs; rhs; rw [sumRange]
    rw [Nat.add_assoc a, Nat.add_assoc]

private theorem jump (a : Nat → Nat) (r i n m : Nat) :
    ones a (r+2^m) i n ≤ 2 * ones a r i (n+2^m) := by
  let f := fun j => d a r j % 2
  have dis : ones a (r+2^m) i n ≤ sumRange (fun j => f j + f (j+2^m)) i n := by
    apply sumRange_mono
    intro k _
    rw [frobenius_jump]
    exact Nat.mod_le _ _
  have shift (b : Nat) : sumRange (fun j => f (j+2^m)) i b = sumRange f (i+2^m) b := by
    induction b with
    | zero => rfl
    | succ b ih =>
      rw [sumRange, sumRange, ih, show i+b+2^m=i+2^m+b by omega]
  rw [sumRange_add, shift] at dis
  have left := cat f i n (2^m)
  have right := cat f i (2^m) n
  rw [Nat.add_comm (2^m) n] at right
  change ones a (r+2^m) i n ≤ 2*sumRange f i (n+2^m)
  omega

/-- A mismatch at a dyadic lag needs a witness on every earlier row.
Each jump doubles the maximum multiplicity of one witness. -/
theorem mass_transfer (a : Nat → Nat) (r i n : Nat) (ms : List Nat) :
    ones a (r+jumps ms) i n ≤ 2^ms.length * ones a r i (n+jumps ms) := by
  induction ms generalizing n with
  | nil => simp [jumps]
  | cons m ms ih =>
    rw [jumps, show r+(2^m+jumps ms)=(r+jumps ms)+2^m by omega]
    have h := Nat.mul_le_mul_left 2 (ih (n+2^m))
    rw [← Nat.mul_assoc, Nat.mul_comm 2 (2^ms.length), ← Nat.pow_succ,
      Nat.add_assoc n] at h
    exact Nat.le_trans (jump a (r+jumps ms) i n m) h

def mismatches (i n P : Nat) : Nat :=
  sumRange (fun j => (primeColor j % 2 + primeColor (j+P) % 2) % 2) i n

/-- Each dyadic jump can at most double the odd mass used to bound sign mismatches. -/
theorem dyadic_mismatches (r i n m : Nat) (ms : List Nat)
    (depth : r+jumps ms=2^m-1) :
    mismatches i n (2^m) ≤ 2^ms.length * ones h1 r i (n+jumps ms) := by
  have b := mass_transfer h1 r i n ms
  rw [depth] at b
  have f : (fun j => d h1 (2^m-1) j % 2) =
      (fun j => (primeColor j % 2 + primeColor (j+2^m) % 2) % 2) :=
    funext (mersenne_halfRow_bit m)
  unfold ones at b
  rw [f] at b
  exact b

def heavy (a : Nat → Nat) (q j : Nat) : Nat := if q ≤ a j then 1 else 0

/-- An odd witness in a q-divisible interval requires a raw site of
height at least q. Each such site covers at most r+1 starting positions. -/
theorem heavy_sources (a : Nat → Nat) (q r i n : Nat)
    (div : ∀ j, i ≤ j → j < i+n → q ∣ d a r j) :
    ones a r i n ≤ (r+1)*sumRange (heavy a q) i (n+r) := by
  have mul (k : Nat) : sumRange (fun y => (r+1)*heavy a q y) i k =
      (r+1)*sumRange (heavy a q) i k := by
    induction k with
    | zero => simp [sumRange]
    | succ k ih => rw [sumRange, sumRange, ih, Nat.mul_add]
  rw [← mul]
  apply cover i n i (n+r) _ _ (fun x y => x ≤ y ∧ y ≤ x+r ∧ q ≤ a y)
  · intro x _ _; omega
  · intro x l u p
    have b := Nat.le_of_dvd (by omega : 0 < d a r x) (div x l u)
    obtain ⟨yl,yu,yb⟩ := leaf_bounds a r x
    exact ⟨_,by omega,by omega,yl,yu,Nat.le_trans b yb⟩
  · intro y _ _ x z _ _ _ _ _ p b
    rw [heavy,ite_eq_left p.2.2,Nat.mul_one]
    omega

end Conjecture.RankObstructions
