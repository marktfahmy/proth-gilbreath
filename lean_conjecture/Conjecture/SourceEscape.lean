import Conjecture.GreedyFootprint
import Conjecture.FiniteCheck

namespace Conjecture.SourceEscape

open GreedyFootprint

private theorem adjacent (a : Nat → Nat) (s i : Nat) :
    leaf a s i ≤ leaf a s (i+1) := by
  induction s generalizing i with
  | zero => simp [leaf]
  | succ s ih =>
    have left := ih i
    have right := ih (i+1)
    simp only [leaf]
    split <;> split <;> omega

theorem source_time_mono (a : Nat → Nat) (i s t : Nat) (st : s ≤ t) :
    leaf a s i ≤ leaf a t i := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le st
  induction u with
  | zero => exact Nat.le_refl _
  | succ u ih =>
    have step := adjacent a (s+u) i
    change leaf a s i ≤ leaf a ((s+u)+1) i
    rw [leaf]; split <;> omega

private theorem across (a : Nat → Nat) (s i u : Nat) :
    leaf a s i ≤ leaf a s (i+u) := by
  induction u with
  | zero => exact Nat.le_refl _
  | succ u ih => exact Nat.le_trans ih (adjacent a s (i+u))

private theorem horizontal_zero (a : Nat → Nat) (r c : Nat)
    (hz : ∀ u, d a (r+u) c = 0) : ∀ j, c ≤ j → d a r j = 0 := by
  have extend (k t : Nat) : d a (r+t) (c+k) = 0 := by
    induction k generalizing t with
    | zero => exact hz t
    | succ k ih =>
      have next := ih (t+1)
      change absDiff (d a (r+t) (c+k)) (d a (r+t) (c+k+1)) = 0 at next
      rw [ih t] at next
      simpa [absDiff, Nat.add_assoc] using next
  intro j hj
  simpa only [Nat.add_zero, Nat.add_sub_cancel' hj] using extend (j-c) 0

/-- Once the column on the right has advanced past J, a column that never
advances must repeatedly subtract its right neighbor. Its minimum is attained,
after which that neighbor is zero at all times. -/
private theorem advance_left (a : Nat → Nat) (J i : Nat)
    (live : ∀ r c, ∃ j, c ≤ j ∧ 0 < d a r j)
    (next : ∃ R, J < leaf a R (i+1)) : ∃ T, J < leaf a T i := by
  apply Classical.byContradiction
  intro stuck
  obtain ⟨R, cut⟩ := next
  have drain (t : Nat) (ht : R ≤ t) :
      d a (t+1) i + d a t (i+1) = d a t i := by
    have gt := Nat.lt_of_lt_of_le cut (source_time_mono a (i+1) R t ht)
    by_cases small : d a t (i+1) ≤ d a t i
    · simp only [d,absDiff]; omega
    · exact False.elim (stuck ⟨t+1, by simpa [leaf,small] using gt⟩)
  obtain ⟨m,⟨T,hT,val⟩,minimal⟩ := least_nat_witness
    (P := fun x => ∃ t, R ≤ t ∧ d a t i = x)
    ⟨d a R i, R, Nat.le_refl _, rfl⟩
  have constant (u : Nat) : d a (T+u) i = m := by
    induction u with
    | zero => exact val
    | succ u ih =>
      have dec := drain (T+u) (by omega)
      have lb := minimal _ ⟨T+u+1,by omega,rfl⟩
      rw [← Nat.add_assoc]
      omega
  have zero (u : Nat) : d a (T+u) (i+1) = 0 := by
    have dec := drain (T+u) (by omega)
    have old := constant u
    have new := constant (u+1)
    rw [← Nat.add_assoc] at new
    omega
  obtain ⟨j,ge,pos⟩ := live T (i+1)
  have := horizontal_zero a T (i+1) zero j ge
  omega

/-- Operational criterion for the entire infinite triangle: its root's source
escapes every fixed prefix exactly when no finite row has a zero spatial tail. -/
theorem source_escape_iff (a : Nat → Nat) :
    (∀ J, ∃ T, ∀ s, T ≤ s → J < leaf a s 0) ↔
      ∀ r c, ∃ j, c ≤ j ∧ 0 < d a r j := by
  constructor
  · intro escape r c
    apply Classical.byContradiction
    intro absent
    have zeros (u i : Nat) (hi : c ≤ i) : d a (r+u) i = 0 := by
      induction u generalizing i with
      | zero => exact Nat.eq_zero_of_not_pos (fun hp => absent ⟨i,hi,hp⟩)
      | succ u ih =>
        change absDiff (d a (r+u) i) (d a (r+u) (i+1)) = 0
        rw [ih i hi,ih (i+1) (by omega)]; rfl
    have fixed (u : Nat) : leaf a (r+u) c = leaf a r c := by
      induction u with
      | zero => rfl
      | succ u ih =>
        change leaf a ((r+u)+1) c = _
        rw [leaf, zeros u c (by omega), zeros u (c+1) (by omega), ite_eq_left (by decide), ih]
    obtain ⟨T,passed⟩ := escape (leaf a r c)
    have gt := passed (r+T) (by omega)
    have le := across a (r+T) 0 c
    rw [Nat.zero_add, fixed T] at le
    omega
  · intro live J
    have up (k i : Nat) (eqn : i+k=J+1) : ∃ T, J < leaf a T i := by
      induction k generalizing i with
      | zero => exact ⟨0,by change J<i; omega⟩
      | succ k ih => exact advance_left a J i live (ih (i+1) (by omega))
    obtain ⟨T,gt⟩ := up (J+1) 0 (by omega)
    exact ⟨T,fun s hs => Nat.lt_of_lt_of_le gt (source_time_mono a 0 T s hs)⟩

/-- Only the explicitly quantified prime-run input is used here. Shiu's
published result supplies it in ordinary mathematics. -/
theorem prime_source_escape_of_runs
    (runs : ∀ L C b, (b=1 ∨ b=3) → ∃ k, C ≤ k ∧
      ∀ j < L, nthPrime (k+j+1) % 4 = b) :
    ∀ J, ∃ T, ∀ s, T ≤ s → J < leaf h1 s 0 := by
  apply (source_escape_iff h1).mpr
  intro r c
  apply Classical.byContradiction
  intro absent
  let D := 2^(r+1)
  have pos : 0 < D := Nat.pow_pos (by decide)
  have per (i : Nat) (hi : c ≤ i) :
      nthPrime (i+1)%4 = nthPrime (i+D+1)%4 := by
    apply ShallowPrimes.even_block_prime_period r i (r+1)
    · exact Nat.le_of_lt Nat.lt_two_pow_self
    · intro j _
      have zero : d h1 r (i+j) = 0 := Nat.eq_zero_of_not_pos
        (fun hp => absent ⟨i+j,by omega,hp⟩)
      change d h1 r (i+j) % 2 = 0
      simp [zero]
  obtain ⟨k,hk,ones⟩ := runs D c 1 (Or.inl rfl)
  have forever (j : Nat) : nthPrime (k+j+1)%4 = 1 := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      by_cases short : j < D
      · exact ones j short
      · have step := per (k+(j-D)) (by omega)
        rw [show k+(j-D)+D=k+j by omega] at step
        exact step.symm.trans (ih (j-D) (by omega))
  obtain ⟨p,after,three⟩ := runs 1 k 3 (Or.inr rfl)
  have one := forever (p-k)
  rw [Nat.add_sub_cancel' after] at one
  have neq := three 0 (by decide)
  simp only [Nat.add_zero] at neq
  omega

private def checkedRow (r : Nat) : List Nat :=
  Nat.rec (primesBelow 256) (fun _ xs => finiteDiff xs) r

private theorem checkedRow_eq (r i : Nat) (inside : i < (checkedRow r).length) :
    (checkedRow r)[i]! = d nthPrime r i := by
  induction r generalizing i with
  | zero => exact primesBelow_get inside
  | succ r ih => exact finiteDiff_agrees ih i inside

set_option maxRecDepth 8192 in
/-- An unbounded-horizon consequence of the actual primes below 256. -/
theorem prime_failure_source_ge_43 (s : Nat) (bad : 2 ≤ h s 0) :
    43 ≤ leaf h1 s 0 := by
  have size : primeCountBelow 256 = 54 := by decide +kernel
  have past : 9 ≤ s := by
    apply Nat.le_of_not_gt
    intro short
    have ok := (gilbreathBelow_iff_boundary 256).mp gilbreathBelow_256 s (by omega)
    omega
  refine source_after_cut h1 9 43 1 ?_ s 0 past bad
  intro j hj
  have len : (checkedRow 10).length = 44 := by decide +kernel
  have cap : ∀ k : Fin 44, (checkedRow 10)[k.val]! ≤ 2 := by decide +kernel
  have finite := cap ⟨j+1,by omega⟩
  change (checkedRow 10)[j+1]! ≤ 2 at finite
  rw [checkedRow_eq 10 (j+1) (by omega), prime_tail_half 9 j] at finite
  change h 9 j ≤ 1
  omega

theorem row_two_origin : h 2 0 = 1 := by
  rcases first_half_gaps with ⟨x,y,z⟩
  change absDiff (absDiff (h1 0) (h1 1)) (absDiff (h1 1) (h1 2)) = 1
  rw [x,y,z]
  decide

theorem half_gap_pos (u : Nat) : 0 < h1 u := by
  have eqn := prime_tail_half 0 u
  have inc := nthPrime_lt_succ (u+1)
  change nthPrime (u+1) < nthPrime (u+2) at inc
  change absDiff (nthPrime (u+1)) (nthPrime (u+2)) = 2*h1 u at eqn
  unfold absDiff at eqn
  omega

/-- Repeated equal half-gaps past three must be multiples of three. This
forces an extra unit of loss when the source cap is a nonmultiple of three. -/
theorem row_two_source_cap (G i : Nat) (hg : 3 ≤ G) (unit : ¬ 3 ∣ 2*G)
    (small : h1 (leaf h1 2 i) ≤ G) : h 2 i ≤ G-2 := by
  by_cases atStart : i=0
  · rw [atStart, row_two_origin]; omega
  let x := h1 i
  let y := h1 (i+1)
  let z := h1 (i+2)
  change h1 (if absDiff y z ≤ absDiff x y then (if y ≤ x then i else i+1)
    else (if z ≤ y then i+1 else i+2)) ≤ G at small
  have hx : 0<x := half_gap_pos i
  have hy : 0<y := half_gap_pos (i+1)
  have hz : 0<z := half_gap_pos (i+2)
  change absDiff (absDiff x y) (absDiff y z) ≤ G-2
  apply Nat.le_of_not_gt
  intro large
  have shape : (x=y ∧ (x=1 ∨ x=G)) ∨ (y=z ∧ (y=1 ∨ y=G)) := by
    by_cases c : absDiff y z ≤ absDiff x y
    · by_cases l : y ≤ x
      · have src : x ≤ G := by simpa only [ite_eq_left c, ite_eq_left l] using small
        unfold absDiff at *; omega
      · have src : y ≤ G := by simpa only [ite_eq_left c, ite_eq_right l] using small
        unfold absDiff at *; omega
    · by_cases l : z ≤ y
      · have src : y ≤ G := by simpa only [ite_eq_right c, ite_eq_left l] using small
        unfold absDiff at *; omega
      · have src : z ≤ G := by simpa only [ite_eq_right c, ite_eq_right l] using small
        unfold absDiff at *; omega
  have exclude (n : Nat) (hn : i ≤ n) (eqn : h1 n = h1 (n+1))
      (choices : h1 n = 1 ∨ h1 n = G) : False := by
    have past := nthPrime_strict (show 1 < n+1 by omega)
    rw [nthPrime_one] at past
    have bound := ShallowPrimes.prime_grid_length n 1 3 (by decide) past (by omega) (by
      intro k hk
      have : k=0 := by omega
      subst k
      change 3 ∣ absDiff (h1 n) (h1 (n+1))
      simp [eqn, absDiff])
    omega
  rcases shape with ⟨eqn,choices⟩ | ⟨eqn,choices⟩
  · exact exclude i (by omega) eqn choices
  · exact exclude (i+1) (by omega) eqn choices

theorem row_two_small_source (i : Nat) (small : h1 (leaf h1 2 i) ≤ 4) : h 2 i ≤ 2 :=
  row_two_source_cap 4 i (by decide) (by decide) small

/-- Every failed canonical half-apex must be supplied by an ordinary prime
gap of at least ten, wherever that gap occurs in the sequence. -/
theorem prime_failure_source_half_gap_ge_five (s : Nat) (bad : 2 ≤ h s 0) :
    5 ≤ h1 (leaf h1 s 0) := by
  have past : 2 ≤ s := by
    have idx := prime_failure_source_ge_43 s bad
    cases s with
    | zero => change 43 ≤ 0 at idx; omega
    | succ s =>
      cases s with
      | zero => simp only [leaf] at idx; split at idx <;> omega
      | succ s => omega
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le past
  apply Nat.le_of_not_gt
  intro small
  have excluded := strict_source_cap h1 2 4 2 t row_two_small_source
    (by change ¬ 2 ∣ h 2 0; rw [row_two_origin]; decide) (by omega)
  change h (2+t) 0 < 2 at excluded
  omega

/-- A size-five source failing at half-depth t+2 forces both a
three-divisible fixed-depth block and a period on the indexed prime prefix. -/
theorem five_source_period (t : Nat) (bad : 2 ≤ h (2+t) 0)
    (small : h1 (leaf h1 (2+t) 0) ≤ 5) :
    ∃ r j, r < t ∧ j+r ≤ t ∧ (∀ k ≤ r, 3 ∣ h 2 (j+k)) ∧
      ∀ m, r+4 ≤ 2^m → ∀ i, i+2^m ≤ t+3 →
        nthPrime (i+1)%4 = nthPrime (i+2^m+1)%4 := by
  obtain ⟨r,j,hr,hj,three,even⟩ := split_at_single_loss h1 2 5 t
    (fun i => row_two_source_cap 5 i (by decide) (by decide)) row_two_origin small bad
  refine ⟨r,j,hr,hj,three,?_⟩
  intro m hm i hi
  apply ShallowPrimes.even_block_prime_period (2+(r+1)) i m (by omega)
  intro k hk
  exact Nat.mod_eq_zero_of_dvd (even (i+k) (by omega))

private theorem coprime_two (q : Nat) (prime : IsPrime q) (odd : 2 < q) : Nat.Coprime q 2 := by
  rcases prime.2 _ (Nat.gcd_dvd_left q 2) with e|e
  · exact e
  · have dv := Nat.gcd_dvd_right q 2
    rw [e] at dv
    have := Nat.le_of_dvd (by decide : 0<2) dv
    omega

/-- If q is an odd prime factor of G−1, an entry retaining G−1 would put
all the prime positions in its cone on a nonconstant grid modulo q. -/
theorem prime_cap_of_gap_factor (s i G q : Nat) (hg : 2 ≤ G)
    (prime : IsPrime q) (odd : 2 < q) (factor : q ∣ G-1)
    (past : q < nthPrime (i+1)) (length : q ≤ s+3)
    (small : h1 (leaf h1 (1+s) i) ≤ G) : h (1+s) i ≤ G-2 := by
  apply Nat.le_of_not_gt
  intro large
  obtain ⟨⟨k,hk,one⟩,all⟩ := unit_loss_forces_grid h1 s i G half_gap_pos hg small
    (by change G-2 < d h1 (1+s) i at large; omega)
  have grid (j : Nat) (hj : j < s+1) : q ∣ h 1 (i+j) :=
    Nat.dvd_trans factor (all j (by omega))
  have unit : ¬ q ∣ 2*h1 i := by
    intro dv
    have first : q ∣ h1 i := (coprime_two q prime odd).dvd_of_dvd_mul_left dv
    have raw := (PrimeLandmarks.divisible_seed_iff h1 q 1 i (s+1) (by
      intro j hj; simpa only [show j=0 by omega,Nat.add_zero] using first)).mp grid
    have absurd := raw k (by omega)
    rw [one] at absurd
    have := Nat.le_of_dvd (by decide : 0<1) absurd
    omega
  have := ShallowPrimes.prime_grid_length i (s+1) q prime past unit grid
  omega

/-- For an odd prime q congruent to two modulo three, a source at most
q+2 cannot retain q in a cone containing q prime positions past q. -/
theorem prime_cap_two_mod_three (q s i : Nat) (prime : IsPrime q)
    (odd : 2 < q) (residue : q%3=2) (past : q < nthPrime (i+1))
    (length : q ≤ s+3) (small : h1 (leaf h1 (1+s) i) ≤ q+2) : h (1+s) i < q := by
  apply Nat.lt_of_not_ge
  intro large
  have starts (j : Nat) (ij : i ≤ j) : q < nthPrime (j+1) := by
    by_cases eqn : i=j
    · simpa [eqn] using past
    · exact Nat.lt_trans past (nthPrime_strict (by omega))
  have cap (j : Nat) (ij : i ≤ j) (_ : j ≤ i+s)
      (bound : h1 (leaf h1 1 j) ≤ q+2) : d h1 1 j ≤ q := by
    have before := half_gap_pos j
    have after := half_gap_pos (j+1)
    change h1 (if h1 (j+1) ≤ h1 j then j else j+1) ≤ q+2 at bound
    change absDiff (h1 j) (h1 (j+1)) ≤ q
    apply Nat.le_of_not_gt
    intro high
    have pair : (h1 j = 1 ∧ h1 (j+1) = q+2) ∨ (h1 j = q+2 ∧ h1 (j+1)=1) := by
      unfold absDiff at high
      split at bound <;> omega
    have grid : 3 ∣ h 1 j := by
      change 3 ∣ absDiff (h1 j) (h1 (j+1))
      unfold absDiff
      omega
    have impossible := ShallowPrimes.prime_grid_length j 1 3 (by decide)
      (by have := starts j ij; omega) (by omega) (by
        intro k hk; simpa only [show k=0 by omega,Nat.add_zero] using grid)
    omega
  obtain ⟨⟨j,lo,hi,source,hit⟩,all⟩ := saturated_cut h1 1 s i (q+2) q cap small large
  have grid (k : Nat) (hk : k < s+1) : q ∣ h 1 (i+k) := all k (by omega)
  have unit : ¬ q ∣ 2*h1 i := by
    intro dv
    have first := (coprime_two q prime odd).dvd_of_dvd_mul_left dv
    have raw := (PrimeLandmarks.divisible_seed_iff h1 q 1 i (s+1) (by
      intro k hk; simpa only [show k=0 by omega,Nat.add_zero] using first)).mp grid
    have left := raw (j-i) (by omega)
    have right := raw (j+1-i) (by omega)
    rw [show i+(j-i)=j by omega] at left
    rw [show i+(j+1-i)=j+1 by omega] at right
    have lb := Nat.le_of_dvd (half_gap_pos j) left
    have rb := Nat.le_of_dvd (half_gap_pos (j+1)) right
    change absDiff (h1 j) (h1 (j+1)) = q at hit
    change h1 (if h1 (j+1) ≤ h1 j then j else j+1) ≤ q+2 at source
    unfold absDiff at hit
    split at source <;> omega
  have := ShallowPrimes.prime_grid_length i (s+1) q prime past unit grid
  omega

/-- All descendants of an ordinary gap at most fourteen are at most four at
half-depth three, including the exceptional primes three and five. -/
theorem row_three_seven_source (i : Nat) (small : h1 (leaf h1 3 i) ≤ 7) :
    h 3 i ≤ 4 := by
  by_cases start : i < 2
  · have len : (checkedRow 4).length = 50 := by decide +kernel
    have finite : ∀ j : Fin 2, (checkedRow 4)[j.val+1]! ≤ 8 := by decide +kernel
    have bound := finite ⟨i,start⟩
    change (checkedRow 4)[i+1]! ≤ 8 at bound
    rw [checkedRow_eq 4 (i+1) (by omega),prime_tail_half 3 i] at bound
    omega
  · apply Nat.le_of_lt_succ
    apply prime_cap_two_mod_three 5 2 i (by decide) (by decide) (by decide) _ (by decide) small
    have first : nthPrime 2 = 5 := by
      change nextPrime (nthPrime 1) = 5
      rw [nthPrime_one]
      exact nextPrime_eq_of_checked_interval (by decide) (by decide) (by decide)
    rw [←first]
    exact nthPrime_strict (by omega)

/-- A canonical first failure from an ordinary gap of at most fourteen ends
a record run of zero bits measured from any qualifying marked cut. -/
theorem seven_source_record (u t : Nat)
    (breaks : ∀ j ≤ t, ∃ k ≤ u, ¬ 4 ∣ h 3 (j+k))
    (marker : h (3+u) 0 = 1) (small : h1 (leaf h1 ((3+u)+t) 0) ≤ 7)
    (safe : ∀ k < t, h ((3+u)+k) 0 ≤ 1) (bad : 2 ≤ h ((3+u)+t) 0) :
    ∃ r < t, h ((3+u)+t) 0 = 2 ∧ h ((3+u)+r) 0 = 1 ∧
      (∀ k ≤ r, 3 ∣ h (3+u) (t-r+k)) ∧
      (∀ k, r < k → k ≤ t → h ((3+u)+k) 0 % 2 = 0) ∧
      ∀ v, v+(t-r) ≤ r+1 → ∃ k < t-r, h ((3+u)+(v+k)) 0 = 1 :=
  record_after_four_cut h1 3 7 u t row_three_seven_source breaks marker small safe bad

end Conjecture.SourceEscape
