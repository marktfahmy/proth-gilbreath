import Conjecture.Defs

namespace Conjecture

/-- The linear parity evolution depends only on the input bits. -/
def bitRow (a : Nat → Nat) : Nat → Nat → Nat
  | 0, i => a i % 2
  | s+1, i => (bitRow a s i + bitRow a s (i+1)) % 2

theorem absDiff_bit (x y : Nat) : absDiff x y % 2 = (x % 2 + y % 2) % 2 := by
  unfold absDiff
  omega

theorem bitRow_exact (a : Nat → Nat) (s i : Nat) :
    bitRow a s i = d a s i % 2 := by
  induction s generalizing i with
  | zero => rfl
  | succ s ih => simp only [bitRow, d, ih, absDiff_bit]

/-- The two surviving offsets can be read at any starting row. -/
theorem frobenius_jump (a : Nat → Nat) (m r i : Nat) :
    d a (r + 2^m) i % 2 = (d a r i % 2 + d a r (i+2^m) % 2) % 2 := by
  induction m generalizing r i with
  | zero => simp only [Nat.pow_zero, d, absDiff_bit]
  | succ m ih =>
    have he : 2^(m+1) = 2^m + 2^m := by rw [Nat.pow_succ]; omega
    rw [he, ← Nat.add_assoc, ih]
    rw [ih, ih, Nat.add_assoc]
    omega

/-- The quotient loses the smaller quotient and a borrow if the larger entry is even
and the smaller entry odd. -/
theorem excess_step {x y : Nat} (hxy : y ≤ x) :
    absDiff x y / 2 = x/2 - (y/2 + (if x%2 < y%2 then 1 else 0)) := by
  unfold absDiff
  split <;> omega

/-- A backwards path pays the parity bit of the sibling it passes at each fork. -/
inductive TollPath (a : Nat → Nat) : Nat → Nat → Nat → Nat → Prop
  | leaf (i) : TollPath a 0 i i 0
  | left {s i j c} : TollPath a s i j c →
      TollPath a (s+1) i j (c + bitRow a s (i+1))
  | right {s i j c} : TollPath a s (i+1) j c →
      TollPath a (s+1) i j (c + bitRow a s i)

theorem path_endpoint {a s i j c} (hp : TollPath a s i j c) :
    i ≤ j ∧ j ≤ i+s := by
  induction hp <;> omega

theorem exists_surviving_path (a : Nat → Nat) (s i : Nat) :
    ∃ j c, TollPath a s i j c ∧ d a s i + c ≤ a j := by
  induction s generalizing i with
  | zero => exact ⟨i, 0, .leaf i, Nat.le_refl _⟩
  | succ s ih =>
    by_cases hle : d a s (i+1) ≤ d a s i
    · obtain ⟨j,c,p,hp⟩ := ih i
      refine ⟨j, _, .left p, ?_⟩
      simp only [d, bitRow_exact, absDiff]
      omega
    · obtain ⟨j,c,p,hp⟩ := ih (i+1)
      refine ⟨j, _, .right p, ?_⟩
      simp only [d, bitRow_exact, absDiff]
      omega

theorem gilbreath_of_path_tolls
    (H : ∀ s j c, TollPath h1 s 0 j c → h1 j ≤ c+1) : GilbreathConjecture := by
  apply gilbreath_iff_boundary.mpr
  intro s
  obtain ⟨j,c,p,hp⟩ := exists_surviving_path h1 s 0
  have := H s j c p
  change d h1 s 0 ≤ 1
  omega

/-- The largest remaining budget among the two possible predecessor paths.
`cap` can be any upper bound on the starting values. -/
def parityEnvelope (a cap : Nat → Nat) : Nat → Nat → Nat
  | 0, i => cap i
  | s+1, i => max (parityEnvelope a cap s i - bitRow a s (i+1))
                  (parityEnvelope a cap s (i+1) - bitRow a s i)

theorem le_parityEnvelope (a cap : Nat → Nat) (s i : Nat)
    (H : ∀ j, i ≤ j → j ≤ i+s → a j ≤ cap j) :
    d a s i ≤ parityEnvelope a cap s i := by
  induction s generalizing i with
  | zero => exact H i (by omega) (by omega)
  | succ s ih =>
    have hl := ih i (by intro j h lo; exact H j h (by omega))
    have hr := ih (i+1) (by intro j h lo; exact H j (by omega) (by omega))
    simp only [d, absDiff, parityEnvelope, bitRow_exact]
    omega

theorem gilbreath_of_parityEnvelope (cap : Nat → Nat)
    (hc : ∀ j, h1 j ≤ cap j) (H : ∀ s, parityEnvelope h1 cap s 0 ≤ 1) :
    GilbreathConjecture := by
  apply gilbreath_iff_boundary.mpr
  exact fun s => Nat.le_trans (le_parityEnvelope h1 cap s 0 (fun j _ _ => hc j)) (H s)

end Conjecture
