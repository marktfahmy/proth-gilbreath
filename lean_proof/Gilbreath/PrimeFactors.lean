import Gilbreath.Problem
import Init.Data.Nat.Sqrt

namespace Gilbreath.Problem

theorem composite_proper_divisor (n : Nat) (hn : 2 ≤ n) (hc : ¬ Prime n) :
    ∃ d, 2 ≤ d ∧ d < n ∧ d ∣ n := by
  classical
  have hh : ¬ ∀ d, d ∣ n → d=1 ∨ d=n := by
    intro hd
    exact hc ((prime_iff_divisors n).mpr ⟨hn, hd⟩)
  obtain ⟨d, hd⟩ := Classical.not_forall.mp hh
  have hdn : d ∣ n := Classical.byContradiction (fun h => hd (fun he => False.elim (h he)))
  have hne : ¬ (d=1 ∨ d=n) := fun he => hd (fun _ => he)
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
  have hle : d ≤ n := Nat.le_of_dvd (by omega) hdn
  exact ⟨d, by omega, by omega, hdn⟩

theorem exists_prime_factor (n : Nat) (hn : 2 ≤ n) :
    ∃ p, Prime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : Prime n
    · exact ⟨n, hp, Nat.dvd_refl n⟩
    · obtain ⟨d, hd, hlt, hdn⟩ := composite_proper_divisor n hn hp
      obtain ⟨p, hpp, hpd⟩ := ih d hlt hd
      exact ⟨p, hpp, Nat.dvd_trans hpd hdn⟩

theorem composite_small_prime_factor (n : Nat) (hn : 2 ≤ n) (hc : ¬ Prime n) :
    ∃ p, Prime p ∧ p ∣ n ∧ p*p ≤ n := by
  obtain ⟨d, hd, hlt, k, hk⟩ := composite_proper_divisor n hn hc
  have hk2 : 2 ≤ k := by
    by_cases hz : k=0
    · simp [hz] at hk; omega
    by_cases ho : k=1
    · simp [ho] at hk; omega
    omega
  by_cases hdk : d ≤ k
  · obtain ⟨p, hp, hpd⟩ := exists_prime_factor d hd
    have hle := Nat.le_of_dvd (by omega : 0<d) hpd
    refine ⟨p, hp, Nat.dvd_trans hpd ?_, ?_⟩
    · exact ⟨k, hk⟩
    · rw [hk]
      exact Nat.mul_le_mul hle (by omega)
  · obtain ⟨p, hp, hpk⟩ := exists_prime_factor k hk2
    have hle := Nat.le_of_dvd (by omega : 0<k) hpk
    refine ⟨p, hp, Nat.dvd_trans hpk ?_, ?_⟩
    · exact ⟨d, by simpa [Nat.mul_comm] using hk⟩
    · rw [hk]
      exact Nat.mul_le_mul (by omega) hle

theorem prime_iff_no_small_prime_factor (n : Nat) (hn : 2 ≤ n) :
    Prime n ↔ ∀ p, Prime p → p*p ≤ n → ¬ p ∣ n := by
  constructor
  · intro hp p hpp hs hd
    have he := (prime_iff_divisors n).mp hp |>.2 p hd
    have hp2 := hpp.1
    rcases he with he | he
    · omega
    · subst p
      have hmul := Nat.mul_le_mul_left n hn
      omega
  · intro h
    by_cases hp : Prime n
    · exact hp
    · obtain ⟨p, hpp, hd, hs⟩ := composite_small_prime_factor n hn hp
      exact False.elim (h p hpp hs hd)

theorem square_bound_iff (p n : Nat) : p*p ≤ n ↔ p ≤ Nat.sqrt n := by
  have hs := Nat.sqrt_le n
  have ht := Nat.lt_succ_sqrt n
  change n < (Nat.sqrt n+1)*(Nat.sqrt n+1) at ht
  constructor
  · intro h
    by_cases hp : p ≤ Nat.sqrt n
    · exact hp
    · have hm := Nat.mul_le_mul (by omega : Nat.sqrt n+1 ≤ p)
        (by omega : Nat.sqrt n+1 ≤ p)
      omega
  · intro h
    exact Nat.le_trans (Nat.mul_le_mul h h) hs

end Gilbreath.Problem
