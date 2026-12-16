import Conjecture.EastService

namespace Conjecture.EastDepth
open EastService

def lastBad (b : Nat → Nat) : Nat → Nat
  | 0 => 0
  | N+1 => if b N ≤ 1 then lastBad b N else N+1

theorem lastBad_le (b : Nat → Nat) (N : Nat) : lastBad b N ≤ N := by
  induction N with
  | zero => exact Nat.le_refl _
  | succ N ih => simp only [lastBad]; split <;> omega

theorem lastBad_iff (b : Nat → Nat) (N K : Nat) :
    lastBad b N ≤ K ↔ ∀ r, K ≤ r → r < N → b r ≤ 1 := by
  induction N with
  | zero => simp [lastBad]
  | succ N ih =>
    simp only [lastBad]
    by_cases hb : b N ≤ 1
    · simp only [hb, ↓reduceIte, ih]
      constructor
      · intro h r hr hN
        by_cases he : r=N
        · simpa [he] using hb
        · exact h r hr (by omega)
      · intro h r hr hN
        exact h r hr (by omega)
    · simp only [hb, ↓reduceIte]
      constructor
      · intro h r hr hN; omega
      · intro h
        by_cases hn : N+1 ≤ K
        · exact hn
        · exact False.elim (hb (h N (by omega) (by omega)))

def K (a : Nat → Nat) (n : Nat) := lastBad (edge a n) (n+1)

theorem depth_le (a : Nat → Nat) (n : Nat) : K a n ≤ n+1 :=
  lastBad_le _ _

theorem depth_iff (a : Nat → Nat) (n r : Nat) :
    K a n ≤ r ↔ ∀ j, r ≤ j → j ≤ n → edge a n j ≤ 1 := by
  unfold K
  rw [lastBad_iff]
  constructor <;> intro h j hj hn <;> exact h j hj (by omega)

theorem last_nonbinary (a : Nat → Nat) (n : Nat) (hK : 0 < K a n) :
    1 < edge a n (K a n-1) := by
  apply Classical.byContradiction
  intro hn
  have hbound := depth_le a n
  have hs := (depth_iff a n (K a n)).mp (Nat.le_refl _)
  have hsmaller : K a n ≤ K a n-1 := (depth_iff a n (K a n-1)).mpr (by
    intro j hj hjn
    by_cases he : j=K a n-1
    · simpa [he] using (show edge a n (K a n-1) ≤ 1 by omega)
    · exact hs j (by omega) hjn)
  omega

theorem append_depth_certificate (a : Nat → Nat) (n t : Nat)
    (ht : K a n+t ≤ n+1)
    (service : edge a (n+1) (K a n)-1 ≤
      RootLyapunov.sumRange (fun j => edge a n (K a n+j)) 0 t) :
    K a (n+1) ≤ K a n+t := by
  have old := (depth_iff a n (K a n)).mp (Nat.le_refl _)
  have initial : edge a (n+1) (K a n+t) ≤ 1 :=
    (append_binary_iff a n (K a n) t ht
      (fun j hj => old (K a n+j) (by omega) (by omega))).mpr service
  have stable : ∀ s, K a n+t+s ≤ n+1 → edge a (n+1) (K a n+t+s) ≤ 1 := by
    intro s
    induction s with
    | zero => simpa using (fun _ : K a n+t ≤ n+1 => initial)
    | succ s ih =>
      intro hs
      have hp := ih (by omega)
      have ho := old (K a n+t+s) (by omega) (by omega)
      rw [show K a n+t+(s+1)=(K a n+t+s)+1 by omega,
        append_step a n (K a n+t+s) (by omega)]
      unfold absDiff
      omega
  apply (depth_iff a (n+1) (K a n+t)).mpr
  intro j hj hjn
  have h := stable (j-(K a n+t)) (by omega)
  simpa [Nat.add_sub_of_le hj] using h

end Conjecture.EastDepth
