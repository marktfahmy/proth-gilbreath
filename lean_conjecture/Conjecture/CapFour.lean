import Conjecture.BinaryReset
import Conjecture.CapFourPulse
import Conjecture.PulseOrbit

namespace Conjecture.HybridErasure

open Obstruction

/-- A finite modification after any prescribed prefix produces a small
eventually periodic tail. The lifted left edge eventually visits exactly
one and three, periodically, with both values recurring. -/
theorem recurrent_cap_four (a : Nat → Nat) (J : Nat) :
    ∃ f : Nat → Nat, (∀ i, i<J → f i=a i) ∧
      (∀ i, J≤i → 1≤f i ∧ f i≤4) ∧
      (∃ K v, ∀ i, K≤i → f i≤2 ∧ f (i+2^v)=f i) ∧
      ∃ S m, (∀ s, S≤s → d (liftGap f) (s+1) 0=1 ∨ d (liftGap f) (s+1) 0=3) ∧
        (∀ s, S≤s → d (liftGap f) (s+2^m+1) 0=d (liftGap f) (s+1) 0) ∧
        (∀ N, ∃ s, N≤s ∧ d (liftGap f) (s+1) 0=1) ∧
        (∀ N, ∃ s, N≤s ∧ d (liftGap f) (s+1) 0=3) := by
  obtain ⟨b,pre,small,v,repeatTail,zero⟩ := periodic_binary_reset a J
  obtain ⟨f,agree,cap,⟨K,identical,empty⟩,vals,u,_,hit⟩ :=
    finite_cap_four_pulse b J (2^v) J (Nat.pow_pos (by decide)) zero small
  obtain ⟨S,m,_,values,period,ones,threes⟩ := finite_even_orbit f (2^v) K vals empty
    ⟨2^v+u,by omega,hit⟩
  refine ⟨f,fun i hi => (agree i hi).trans (pre i hi),cap,?_,
    S,m,values,period,ones,threes⟩
  have period_pos : 0 < (2:Nat)^v := Nat.pow_pos (by decide)
  refine ⟨K+J+2^v,v,fun i hi => ?_⟩
  rw [identical i (by omega),identical (i+2^v) (by omega),repeatTail i (by omega)]
  exact ⟨(small i (by omega)).2,rfl⟩

/-- The first three genuine half-gaps suffice for safety for every
continuation in the positive alphabet of size three. -/
theorem cap_three_safe (a : Nat → Nat) (initial : ∀ i, i<3 → a i=h1 i)
    (small : ∀ i, 3≤i → 1≤a i ∧ a i≤3) : ∀ s, d a s 0≤1 := by
  obtain ⟨h0,h1',h2⟩ := first_half_gaps
  have v0 := (initial 0 (by decide)).trans h0
  have v1 := (initial 1 (by decide)).trans h1'
  have v2 := (initial 2 (by decide)).trans h2
  have bounds (i : Nat) : 1≤a i ∧ a i≤3 := by
    by_cases hi : 3≤i
    · exact small i hi
    · have eq : i=0 ∨ i=1 ∨ i=2 := by omega
      rcases eq with rfl | rfl | rfl <;> omega
  have cap (i : Nat) : d a 1 i≤2 := by
    have := bounds i
    have := bounds (i+1)
    change absDiff (a i) (a (i+1))≤2
    unfold absDiff; omega
  have marker : d a 1 1=1 := by change absDiff (a 1) (a 2)=1; rw [v1,v2]; decide
  intro s
  cases s with
  | zero => change a 0≤1; omega
  | succ t =>
    rw [Nat.add_comm t 1,d_restart]
    cases t with
    | zero => change absDiff (a 0) (a 1)≤1; rw [v0,v1]; decide
    | succ t => exact ternary_marker (d a 1) (t+1) 0 (fun i _ _ => cap i)
                 ⟨1,by omega,by omega,marker⟩

/-- Four is the least uniform positive half-gap cap allowing repeated full
failures after every prescribed prefix of the actual prime half-gaps. -/
theorem prime_prefix_tail_cap_iff (C : Nat) :
    (∀ J, ∃ f : Nat → Nat, (∀ i, i<J → f i=h1 i) ∧
      (∀ i, J≤i → 1≤f i ∧ f i≤C) ∧
      ∀ N, ∃ k, N≤k ∧ d (liftGap f) (k+1) 0≠1) ↔ 4≤C := by
  constructor
  · intro each
    apply Nat.le_of_not_gt
    intro low
    obtain ⟨f,pre,bounds,bad⟩ := each 3
    have safe := cap_three_safe f pre (fun i hi => by have := bounds i hi; omega)
    obtain ⟨k,_,no⟩ := bad 0
    exact no (liftGap_good_prefix f k (fun t _ => safe t))
  · intro enough J
    obtain ⟨f,pre,bounds,_,_,_,_,_,_,threes⟩ := recurrent_cap_four h1 J
    refine ⟨f,pre,fun i hi => by have := bounds i hi; omega,?_⟩
    intro N
    obtain ⟨k,hk,three⟩ := threes N
    exact ⟨k,hk,by omega⟩

end Conjecture.HybridErasure
