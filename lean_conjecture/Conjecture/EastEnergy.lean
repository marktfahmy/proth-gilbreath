import Conjecture.EastDepth

namespace Conjecture.EastEnergy
open RootLyapunov EastService

theorem local_account (y b : Nat) :
    absDiff y b-1 + min (y-1) b ≤ (y-1)+(b-1) := by
  unfold absDiff
  omega

def cancellation (y b : Nat) : Nat :=
  if y=0 ∨ b=0 then 0 else if y=b then 2*y-2 else 2*min y b-1

theorem local_exact (y b : Nat) :
    absDiff y b-1+cancellation y b = (y-1)+(b-1) := by
  unfold cancellation absDiff
  split
  · rename_i h
    rcases h with h | h <;> omega
  · split <;> omega

theorem service_le_cancellation (y b : Nat) :
    min (y-1) b ≤ cancellation y b := by
  have h := local_exact y b
  have h' := local_account y b
  omega

def energy (a : Nat → Nat) (n : Nat) :=
  sumRange (fun r => edge a n r-1) 0 (n+1)

def service (a : Nat → Nat) (n : Nat) :=
  sumRange (fun r => min (edge a (n+1) r-1) (edge a n r)) 0 (n+1)

def dissipation (a : Nat → Nat) (n : Nat) :=
  sumRange (fun r => cancellation (edge a (n+1) r) (edge a n r)) 0 (n+1)

theorem append_exact_prefix (a : Nat → Nat) (n t : Nat) (ht : t ≤ n+1) :
    edge a (n+1) t-1 +
      sumRange (fun r => cancellation (edge a (n+1) r) (edge a n r)) 0 t =
    a (n+1)-1 + sumRange (fun r => edge a n r-1) 0 t := by
  induction t with
  | zero => simp [sumRange, edge, d]
  | succ t ih =>
    have old := ih (by omega)
    have step := local_exact (edge a (n+1) t) (edge a n t)
    rw [show absDiff (edge a (n+1) t) (edge a n t) =
      edge a (n+1) (t+1) by
        rw [append_step a n t (by omega)]
        unfold absDiff
        omega] at step
    simp only [sumRange, Nat.zero_add]
    omega

theorem apex_exact (a : Nat → Nat) (n : Nat) :
    d a (n+1) 0-1+dissipation a n = a (n+1)-1+energy a n := by
  have h := append_exact_prefix a n (n+1) (Nat.le_refl _)
  simpa [dissipation, energy, edge] using h

theorem total_prefix_exact (a : Nat → Nat) (n T : Nat) (hT : T ≤ n+2) :
    sumRange (fun r => edge a (n+1) r-1) 0 T +
      sumRange (fun t => sumRange (fun r =>
        cancellation (edge a (n+1) r) (edge a n r)) 0 t) 0 T =
    T*(a (n+1)-1) +
      sumRange (fun t => sumRange (fun r => edge a n r-1) 0 t) 0 T := by
  induction T with
  | zero => simp [sumRange]
  | succ T ih =>
    have old := ih (by omega)
    have next := append_exact_prefix a n T (by omega)
    simp only [sumRange, Nat.zero_add, Nat.succ_mul]
    omega

theorem total_energy_exact (a : Nat → Nat) (n : Nat) :
    energy a (n+1) +
      sumRange (fun t => sumRange (fun r =>
        cancellation (edge a (n+1) r) (edge a n r)) 0 t) 0 (n+2) =
    (n+2)*(a (n+1)-1) +
      sumRange (fun t => sumRange (fun r => edge a n r-1) 0 t) 0 (n+2) := by
  exact total_prefix_exact a n (n+2) (Nat.le_refl _)

theorem nonbinary_count_le_energy (a : Nat → Nat) (n : Nat) :
    sumRange (fun r => if edge a n r ≤ 1 then 0 else 1) 0 (n+1) ≤ energy a n := by
  apply sumRange_mono
  intro j hj
  simp only [Nat.zero_add]
  split <;> omega

theorem append_account_prefix (a : Nat → Nat) (n t : Nat) (ht : t ≤ n+1) :
    edge a (n+1) t-1 +
      sumRange (fun r => min (edge a (n+1) r-1) (edge a n r)) 0 t ≤
    a (n+1)-1 + sumRange (fun r => edge a n r-1) 0 t := by
  induction t with
  | zero => simp [sumRange, edge, d]
  | succ t ih =>
    have old := ih (by omega)
    have step := local_account (edge a (n+1) t) (edge a n t)
    rw [show absDiff (edge a (n+1) t) (edge a n t) =
      edge a (n+1) (t+1) by
        rw [append_step a n t (by omega)]
        unfold absDiff
        omega] at step
    simp only [sumRange, Nat.zero_add]
    omega

theorem apex_account (a : Nat → Nat) (n : Nat) :
    d a (n+1) 0-1 + service a n ≤ a (n+1)-1+energy a n := by
  have h := append_account_prefix a n (n+1) (Nat.le_refl _)
  simpa [service, energy, edge] using h

theorem prime_halfroot_account (n : Nat) :
    h (n+1) 0-1 + service h1 n ≤ h1 (n+1)-1+energy h1 n := by
  exact apex_account h1 n

end Conjecture.EastEnergy
