import Gilbreath.Triangle
import Gilbreath.Binary16

namespace Gilbreath.Phase2

/-- Five adjacent inactive screen blocks cover the required 1024+4096 outputs. -/
theorem five_blocks_binary (a : Nat → Nat) (b s₀ : Nat)
    (inactive : ∀ d, d ≤ 4 → BinaryOn (row a s₀) (1024*(b+d)) 1024) :
    BinaryOn (row a s₀) (1024*b) 5120 := by
  intro i hlo hhi
  let d := (i-1024*b)/1024
  have hd : d ≤ 4 := by dsimp [d]; omega
  apply inactive d hd i <;> dsimp [d] <;> omega

/-- Exact indexing for screened outputs: at most 4096 further differences. -/
theorem pass2a_lookahead (a : Nat → Nat) (b s₀ t : Nat) (ht : t ≤ 4096)
    (inactive : ∀ d, d ≤ 4 → BinaryOn (row a s₀) (1024*(b+d)) 1024) :
    BinaryOn (row a (s₀+t)) (1024*b) 1024 := by
  have h := binary_propagation (row a s₀) (1024*b) 5120 t
    (five_blocks_binary a b s₀ inactive)
  intro i hi hj
  have hh := h i hi (by omega)
  simpa only [← row_add] using hh

theorem five_blocks_input_bound (b d s₀ total : Nat) (hd : d ≤ 4)
    (h : 1024*(b+5)+s₀ ≤ total) :
    1024*(b+d)+(1024+s₀) ≤ total := by omega

/-- Linearization of the warp's lane/register storage, with exact inverse. -/
theorem register_index_inverse (registers position : Nat) (_hr : 0 < registers) :
    (position/registers)*registers + position%registers = position := by
  simpa [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div position registers

theorem register_neighbor (lane j registers : Nat) (_hj : j+1 < registers) :
    lane*registers+j+1 = lane*registers+(j+1) := by omega

theorem shuffle_neighbor (lane registers : Nat) :
    lane*registers+(registers-1)+1 = (lane+1)*registers ∨ registers = 0 := by
  by_cases h : registers = 0
  · exact Or.inr h
  · left; rw [Nat.add_mul]; omega

/-- An arbitrary final-lane fill cannot enter a valid output's dependency cone. -/
def boundedStep (capacity : Nat) (fill : Nat → Nat) (a : Nat → Nat) (i : Nat) : Nat :=
  if i+1 < capacity then absDiff (a i) (a (i+1)) else fill i

def boundedRun (capacity : Nat) (fill a : Nat → Nat) : Nat → Nat → Nat
  | 0, i => a i
  | s+1, i => boundedStep capacity fill (boundedRun capacity fill a s) i

theorem boundedRun_exact (capacity : Nat) (fill a : Nat → Nat) (s i : Nat)
    (h : i+s < capacity) : boundedRun capacity fill a s i = row a s i := by
  induction s generalizing i with
  | zero => rfl
  | succ s ih =>
    change (if i+1 < capacity then _ else _) = _
    simp only [show i+1 < capacity by omega, ↓reduceIte]
    rw [ih i (by omega), ih (i+1) (by omega)]
    rfl

theorem pass2a_register_capacity (p step : Nat) (hp : p < 1024) (hs : step ≤ 256) :
    p+step < 32*40 := by omega

theorem pass2a_register_capacity384 (p step : Nat) (hp : p < 1024) (hs : step ≤ 384) :
    p+step < 32*44 := by omega

/-- Source loops with s ≤ max_k_limit inspect the row max_k_limit+1. -/
theorem inspected_row_offbyone : (4096 : Nat)+1 = 4097 ∧ ¬ (4097 : Nat) ≤ 4096 := by decide

end Gilbreath.Phase2
