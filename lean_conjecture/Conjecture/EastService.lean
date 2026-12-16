import Conjecture.RootLyapunov

namespace Conjecture.EastService
open RootLyapunov

def scan (b : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | t+1 => absDiff (scan b x t) (b t)

theorem excess_step (x b : Nat) (hb : b ≤ 1) :
    absDiff x b - 1 = (x-1)-b := by
  unfold absDiff
  omega

theorem excess_exact (b : Nat → Nat) (x t : Nat)
    (hb : ∀ j, j < t → b j ≤ 1) :
    scan b x t - 1 = (x-1)-sumRange b 0 t := by
  induction t with
  | zero => simp [scan, sumRange]
  | succ t ih =>
    rw [scan, excess_step _ _ (hb t (by omega)), ih (fun j hj => hb j (by omega))]
    simp only [sumRange, Nat.zero_add]
    omega

theorem binary_iff_service (b : Nat → Nat) (x t : Nat)
    (hb : ∀ j, j < t → b j ≤ 1) :
    scan b x t ≤ 1 ↔ x-1 ≤ sumRange b 0 t := by
  have h := excess_exact b x t hb
  omega

theorem energy_exact (b : Nat → Nat) (x t : Nat)
    (hb : ∀ j, j < t → b j ≤ 1) :
    scan b x t - 1 + min (x-1) (sumRange b 0 t) = x-1 := by
  rw [excess_exact b x t hb]
  omega

def edge (a : Nat → Nat) (n r : Nat) := d a r (n-r)

theorem append_step (a : Nat → Nat) (n r : Nat) (hr : r ≤ n) :
    edge a (n+1) (r+1) = absDiff (edge a n r) (edge a (n+1) r) := by
  unfold edge
  have h₁ : n+1-(r+1) = n-r := by omega
  have h₂ : n+1-r = (n-r)+1 := by omega
  rw [h₁, h₂]
  rfl

theorem append_excess_step (a : Nat → Nat) (n r : Nat) (hr : r ≤ n)
    (hb : edge a n r ≤ 1) :
    edge a (n+1) (r+1)-1 = (edge a (n+1) r-1)-edge a n r := by
  rw [append_step a n r hr]
  unfold absDiff
  omega

theorem append_suffix (a : Nat → Nat) (n K t : Nat) (ht : K+t ≤ n+1)
    (hb : ∀ j, j < t → edge a n (K+j) ≤ 1) :
    edge a (n+1) (K+t)-1 =
      (edge a (n+1) K-1)-sumRange (fun j => edge a n (K+j)) 0 t := by
  induction t with
  | zero => simp [sumRange]
  | succ t ih =>
    have hrec := append_excess_step a n (K+t) (by omega) (hb t (by omega))
    have hprev := ih (by omega) (fun j hj => hb j (by omega))
    simp only [sumRange, Nat.zero_add]
    rw [show K+(t+1) = K+t+1 by omega, hrec, hprev]
    omega

theorem append_binary_iff (a : Nat → Nat) (n K t : Nat) (ht : K+t ≤ n+1)
    (hb : ∀ j, j < t → edge a n (K+j) ≤ 1) :
    edge a (n+1) (K+t) ≤ 1 ↔
      edge a (n+1) K-1 ≤ sumRange (fun j => edge a n (K+j)) 0 t := by
  have h := append_suffix a n K t ht hb
  omega

end Conjecture.EastService
