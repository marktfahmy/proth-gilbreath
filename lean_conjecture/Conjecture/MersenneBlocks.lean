import Conjecture.Residues

namespace Conjecture.MersenneBlocks

private theorem edge_split (a : Nat → Nat) (b t i : Nat) :
    edgeOnes a (b+t) i = edgeOnes a b (i+t) + edgeOnes (d a b) t i := by
  induction t generalizing i with
  | zero => simp [edgeOnes]
  | succ t ih =>
    rw [← Nat.add_assoc, edgeOnes, ih, edgeOnes, bitRow_exact, bitRow_exact, d_restart]
    simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

/-- A horizontal word is all even exactly when its right diagonal is all even. -/
theorem zero_edge_iff (a : Nat → Nat) (t i : Nat) :
    edgeOnes a t i = 0 ↔ ∀ j < t, a (i+j) % 2 = 0 := by
  induction t generalizing a with
  | zero => simp [edgeOnes]
  | succ t ih =>
    rw [Nat.add_comm t 1, edge_split, Nat.add_eq_zero_iff, ih]
    simp only [edgeOnes, bitRow, Nat.zero_add, d]
    constructor
    · rintro ⟨last, dif⟩ j hj
      have back (k : Nat) (hk : k ≤ t) : a (i+(t-k)) % 2 = 0 := by
        induction k with
        | zero => simpa using last
        | succ k step =>
          have right := step (by omega)
          have q := dif (t-(k+1)) (by omega)
          rw [absDiff_bit, show i+(t-(k+1))+1 = i+(t-k) by omega, right] at q
          simpa using q
      simpa only [show t-(t-j)=j by omega] using back (t-j) (by omega)
    · intro all
      refine ⟨all t (by omega), ?_⟩
      intro j hj
      rw [absDiff_bit, all j (by omega), Nat.add_assoc, all (j+1) (by omega)]

/-- Each successive width-B jump takes the exclusive-or of two entries B apart. -/
def jumpBits (z : Nat → Nat) (B i : Nat) : Nat := (z i + z (i+B)) % 2

/-- Count complete horizontal blocks that contain a one, starting at the
Mersenne row and proceeding toward the apex. The remainder is left uncounted. -/
def occupied (B : Nat) : Nat → (Nat → Nat) → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | k+1, z, tail, i =>
    (if (List.range B).any (fun j => z (i+(B*k+tail)+j) == 1) then 1 else 0) +
      occupied B k (jumpBits z B) tail i

private theorem count_le_edge (a : Nat → Nat) (w k r tail i : Nat) (z : Nat → Nat)
    (hz : ∀ j, z j = d a r j % 2) :
    occupied (2^w) k z tail i ≤ edgeOnes (d a r) (2^w*k+tail) i := by
  induction k generalizing r z with
  | zero => simp [occupied]
  | succ k ih =>
    let B := 2^w
    have shifted (j : Nat) : jumpBits z B j = d a (r+B) j % 2 := by
      rw [jumpBits, hz, hz, frobenius_jump]
    have rest := ih (r+B) (jumpBits z B) shifted
    have first : (if (List.range B).any (fun j => z (i+(B*k+tail)+j) == 1)
        then 1 else 0) ≤ edgeOnes (d a r) B (i+(B*k+tail)) := by
      split
      · rename_i yes
        obtain ⟨j, hj, hit⟩ := List.any_eq_true.mp yes
        have inside := List.mem_range.mp hj
        have val := beq_iff_eq.mp hit
        have pos : edgeOnes (d a r) B (i+(B*k+tail)) ≠ 0 := by
          intro hzero
          have contradiction := (zero_edge_iff _ _ _).mp hzero j inside
          rw [hz] at val
          omega
        omega
      · exact Nat.zero_le _
    have splitDepth : B*(k+1)+tail = B+(B*k+tail) := by rw [Nat.mul_succ]; omega
    change _ ≤ edgeOnes (d a r) (B*(k+1)+tail) i
    rw [splitDepth, edge_split, show d (d a r) B = d a (r+B) from
      funext (fun j => (d_restart a r B j).symm)]
    exact Nat.add_le_add first rest

/-- Read the blocks entirely from the two indexed prime residue classes.
Distinct occupied blocks certify distinct odd siblings, at any prefix and
with any power-of-two width. No settlement assumption is needed. -/
theorem prime_block_count_le (m w t i : Nat) :
    occupied (2^w) (t/2^w) (jumpBits primeColor (2^m)) (t%2^w) i ≤
      edgeOnes (h (2^m-1)) t i := by
  apply Nat.le_trans (count_le_edge h1 w (t/2^w) (2^m-1) (t%2^w) i _
    (fun j => ?_))
  · rw [Nat.add_comm (_ * _) _, Nat.mod_add_div]
    exact Nat.le_refl _
  · change (primeColor j + primeColor (j+2^m)) % 2 = h (2^m-1) j % 2
    rw [mersenne_halfRow_bit, Nat.add_mod]

end Conjecture.MersenneBlocks
