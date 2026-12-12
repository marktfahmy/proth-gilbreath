import Conjecture.ShallowPrimes
import Conjecture.LacunaryMarker

namespace Conjecture.PrimeLandmarks

private theorem next_iff {q x y : Nat} (hx : q ∣ x) : q ∣ absDiff x y ↔ q ∣ y := by
  unfold absDiff
  by_cases h : x ≤ y
  · rw [Nat.sub_eq_zero_of_le h, Nat.zero_add]
    exact ⟨fun hd => by simpa [Nat.sub_add_cancel h] using Nat.dvd_add hd hx,
      fun hy => Nat.dvd_sub hy hx⟩
  · have h' : y ≤ x := by omega
    rw [Nat.sub_eq_zero_of_le h', Nat.add_zero]
    exact Nat.dvd_sub_iff_right h' hx

/-- A divisible seed of length r makes the entire depth-r block divisible
exactly when every raw input in its cone is divisible. -/
theorem divisible_seed_iff (a : Nat → Nat) (q r m w : Nat)
    (seed : ∀ j, j < r → q ∣ a (m+j)) :
    (∀ j, j < w → q ∣ d a r (m+j)) ↔ (∀ j, j < r+w → q ∣ a (m+j)) := by
  induction r generalizing a w with
  | zero => simp [d]
  | succ r ih =>
    have one (j : Nat) (hj : j < r) : q ∣ d a 1 (m+j) := by
      apply (next_iff (seed j (by omega))).mpr
      exact seed (j+1) (by omega)
    have top (j : Nat) : d a (r+1) (m+j) = d (d a 1) r (m+j) := by
      rw [← d_restart, Nat.add_comm 1 r]
    simp only [top, ih (d a 1) w one]
    constructor
    · intro dif j hj
      induction j with
      | zero => exact seed 0 (by omega)
      | succ j prev =>
        have last := dif j (by omega)
        exact (next_iff (prev (by omega))).mp last
    · intro raw j hj
      exact (next_iff (raw j (by omega))).mpr (raw (j+1) (by omega))

private theorem gap_color (q i : Nat) :
    q ∣ h1 i ↔ nthPrime (i+2) % (2*q) = nthPrime (i+1) % (2*q) := by
  let u := nthPrime (i+1)
  let v := nthPrime (i+2)
  have inc : u ≤ v := Nat.le_of_lt (nthPrime_lt_succ (i+1))
  have he := prime_tail_half 0 i
  change (u-v)+(v-u)=2*h1 i at he
  rw [Nat.sub_eq_zero_of_le inc, Nat.zero_add] at he
  change q ∣ h1 i ↔ v % (2*q) = u % (2*q)
  constructor
  · rintro ⟨z,hz⟩
    rw [hz, ← Nat.mul_assoc] at he
    have hv : v = u + 2*q*z := by omega
    simp [hv]
  · intro eq
    have hu := Nat.mod_add_div u (2*q)
    have hv := Nat.mod_add_div v (2*q)
    rw [eq] at hv
    have e : v-u = (2*q)*(v/(2*q)-u/(2*q)) := by
      rw [Nat.mul_sub_left_distrib]
      omega
    exact ⟨v/(2*q)-u/(2*q), by rw [Nat.mul_assoc, he] at e; omega⟩

/-- A string of r+1 consecutive primes of one color, followed by a different
color, forces a nondivisible cell at the prescribed depth along this interval. -/
theorem residue_change_forces_cell (q r m w : Nat)
    (seed : ∀ j, j ≤ r → nthPrime (m+1+j) % (2*q) = nthPrime (m+1) % (2*q))
    (changeColor : nthPrime (m+1+r+w) % (2*q) ≠ nthPrime (m+1) % (2*q)) :
    ∃ j, j < w ∧ ¬ q ∣ h r (m+j) := by
  have start : ∀ j, j < r → q ∣ h1 (m+j) := by
    intro j hj
    apply (gap_color q (m+j)).mpr
    rw [show m+j+2 = m+1+(j+1) by omega, show m+j+1 = m+1+j by omega,
      seed (j+1) (by omega), seed j (by omega)]
  apply Classical.byContradiction
  intro none
  have dif (j : Nat) (hj : j < w) : q ∣ h r (m+j) :=
    Classical.byContradiction (fun bad => none ⟨j,hj,bad⟩)
  have raw := (divisible_seed_iff h1 q r m w start).mp dif
  have chain (j : Nat) (hj : j ≤ r+w) :
      nthPrime (m+1+j) % (2*q) = nthPrime (m+1) % (2*q) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have step := (gap_color q (m+j)).mp (raw j (by omega))
      rw [show m+j+2 = m+1+(j+1) by omega, show m+j+1 = m+1+j by omega] at step
      exact step.trans (ih (by omega))
  exact changeColor (by simpa only [Nat.add_assoc] using chain (r+w) (by omega))

/-- The landmark positions give a strict, numerical length bound on a divisible
block starting at any earlier column. No small gap or lower-row edge is needed. -/
theorem prime_block_length_of_landmarks (q r n L m w : Nat) (later : n ≤ m)
    (block : ∀ j, j < L → q ∣ h r (n+j))
    (seed : ∀ j, j ≤ r → nthPrime (m+1+j) % (2*q) = nthPrime (m+1) % (2*q))
    (changeColor : nthPrime (m+1+r+w) % (2*q) ≠ nthPrime (m+1) % (2*q)) :
    L < m-n+w := by
  obtain ⟨j,hj,hit⟩ := residue_change_forces_cell q r m w seed changeColor
  apply Classical.byContradiction
  intro no
  exact hit (by simpa only [show n+(m-n+j)=m+j by omega] using block (m-n+j) (by omega))

/-- Only divisors of the one positive marked cell need residence and change
witnesses. The same window then excludes every common divisor greater than one. -/
theorem no_common_divisor_of_landmarks (r n L t : Nat) (inside : t < L)
    (positive : 0 < h r (n+t))
    (landmarks : ∀ q, 2 ≤ q → q ≤ h r (n+t) → q ∣ h r (n+t) →
      ∃ m w, n ≤ m ∧ m-n+w ≤ L ∧
        (∀ j, j ≤ r → nthPrime (m+1+j) % (2*q) = nthPrime (m+1) % (2*q)) ∧
        nthPrime (m+1+r+w) % (2*q) ≠ nthPrime (m+1) % (2*q)) :
    ∀ q, 2 ≤ q → ¬ (∀ j, j < L → q ∣ h r (n+j)) := by
  intro q hq common
  have divides := common t inside
  obtain ⟨m,w,hm,fit,seed,changeColor⟩ :=
    landmarks q hq (Nat.le_of_dvd positive divides) divides
  have := prime_block_length_of_landmarks q r n L m w hm common seed changeColor
  omega

/-- Three finite pieces of prime data exclude every common divisor in one
window: a dyadic cluster, an equally colored string, and a later opposite color. -/
theorem prime_window_coprime_certificate {r n L z m w t k b Q : Nat} (e : Nat → Nat)
    (inside : z < L) (pos : 0 < t) (width : ∀ j, j ≤ r+1 → e j < k)
    (sites : ∀ j, j ≤ r+1 → nthPrime (n+z+1+j) = b+2*t*2^e j)
    (multiple : ∀ q, 2 ≤ q → q < t*2^k → 2*q ∣ Q)
    (later : n ≤ m) (fit : m-n+w ≤ L)
    (ones : ∀ j, j ≤ r → nthPrime (m+1+j) % Q = 1)
    (opposite : (nthPrime (m+1+r+w)+1) % Q = 0) :
    ∀ q, 2 ≤ q → ¬ (∀ j, j < L → q ∣ h r (n+j)) := by
  obtain ⟨_,positive,small⟩ := LacunaryMarker.canonical_dyadic_marker pos e width sites
  apply no_common_divisor_of_landmarks r n L z inside positive
  intro q hq bound _
  have divides := multiple q hq (by omega)
  have residue (j : Nat) (hj : j ≤ r) : nthPrime (m+1+j) % (2*q) = 1 := by
    have eq := congrArg (fun x => x % (2*q)) (ones j hj)
    simpa only [Nat.mod_mod_of_dvd _ divides, Nat.mod_eq_of_lt (by omega : 1<2*q)] using eq
  have first := residue 0 (by omega)
  simp only [Nat.add_zero] at first
  refine ⟨m,w,later,fit,fun j hj => (residue j hj).trans first.symm,?_⟩
  intro equal
  have zero := congrArg (fun x => x % (2*q)) opposite
  simp only [Nat.mod_mod_of_dvd _ divides, Nat.zero_mod] at zero
  rw [Nat.add_mod,equal,first,Nat.mod_eq_of_lt (by omega : 1<2*q)] at zero
  have two : (1+1)%(2*q)=2 := Nat.mod_eq_of_lt (by omega)
  omega

end Conjecture.PrimeLandmarks
