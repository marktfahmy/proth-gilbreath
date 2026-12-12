import Gilbreath.WheelBarrett
import Gilbreath.PrimeFactors

namespace Gilbreath.WheelPrimality
open Gilbreath.Wheel Gilbreath.Problem

def Eligible (n:Nat) : Prop := toBit (n%30)<8

theorem eligible_finite : ∀r:Fin 30,
    toBit r.val<8 ↔ r.val%2≠0 ∧ r.val%3≠0 ∧ r.val%5≠0 := by decide

theorem eligible_iff (n:Nat) : Eligible n ↔ n%2≠0 ∧ n%3≠0 ∧ n%5≠0 := by
  have h:=eligible_finite ⟨n%30,Nat.mod_lt _ (by decide)⟩
  simpa only [Eligible,Nat.mod_mod_of_dvd _ (show 2∣30 by decide),
    Nat.mod_mod_of_dvd _ (show 3∣30 by decide),
    Nat.mod_mod_of_dvd _ (show 5∣30 by decide)] using h

theorem eligible_divisor (n p:Nat) (hn:Eligible n) (hd:p∣n) : Eligible p := by
  have h:=(eligible_iff n).mp hn
  apply (eligible_iff p).mpr
  refine ⟨?_,?_,?_⟩
  · intro he
    exact h.1 (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero he) hd))
  · intro he
    exact h.2.1 (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero he) hd))
  · intro he
    exact h.2.2 (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero he) hd))

theorem prime_eligible (p:Nat) (hp:Prime p) (h5:5<p) : Eligible p := by
  have h:=(prime_iff_divisors p).mp hp
  apply (eligible_iff p).mpr
  refine ⟨?_,?_,?_⟩
  · intro he; have hd:=h.2 2 (Nat.dvd_of_mod_eq_zero he); omega
  · intro he; have hd:=h.2 3 (Nat.dvd_of_mod_eq_zero he); omega
  · intro he; have hd:=h.2 5 (Nat.dvd_of_mod_eq_zero he); omega

theorem eligible_small_prime (p:Nat) (hp:Prime p) (he:Eligible p) : 7≤p := by
  have h:=(eligible_iff p).mp he
  have h2:=hp.1
  by_cases hg:7≤p
  · exact hg
  · have hc:p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 := by omega
    rcases hc with rfl|rfl|rfl|rfl|rfl <;> simp at h

theorem eligible_quotient (p q:Nat) (he:Eligible (p*q)) : Eligible q := by
  exact eligible_divisor (p*q) q he (Nat.dvd_mul_left q p)

theorem wheel_composite_factor (n:Nat) (hn:7≤n) (he:Eligible n) (hc:¬Prime n) :
    ∃p q, Prime p ∧ 7≤p ∧ Eligible p ∧ Eligible q ∧ n=p*q ∧ p*p≤n := by
  obtain ⟨p,hp,hd,hs⟩:=composite_small_prime_factor n (by omega) hc
  have hep:=eligible_divisor n p he hd
  obtain ⟨q,hq⟩:=hd
  refine ⟨p,q,hp,eligible_small_prime p hp hep,hep,?_,hq,hs⟩
  rw [hq] at he
  exact eligible_quotient p q he

theorem prime_tier_split (p:Nat) (hp:Prime p) (h7:7≤p) : p≤67 ∨ 71≤p := by
  have h:=(eligible_iff p).mp (prime_eligible p hp (by omega))
  omega

/-- Exact wheel candidate theorem used after combining the six source tiers. -/
theorem candidate_prime_iff (n:Nat) (hn:7≤n) (he:Eligible n) :
    Prime n ↔ ¬∃p q, Prime p ∧ 7≤p ∧ Eligible q ∧ n=p*q ∧ p*p≤n := by
  constructor
  · intro hp ⟨p,q,hpp,_,_,heq,hs⟩
    exact (prime_iff_no_small_prime_factor n (by omega)).mp hp p hpp hs ⟨q,heq⟩
  · intro h
    by_cases hp:Prime n
    · exact hp
    · obtain ⟨p,q,hpp,hp7,_,heq,hprod,hs⟩:=wheel_composite_factor n hn he hp
      exact False.elim (h ⟨p,q,hpp,hp7,heq,hprod,hs⟩)

end Gilbreath.WheelPrimality
