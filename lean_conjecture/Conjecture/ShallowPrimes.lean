import Conjecture.Residues

namespace Conjecture.ShallowPrimes

/-- A grid in the first differenced half-gap row puts the actual prime positions
on a modular arithmetic progression, including both end primes of the cone. -/
theorem prime_grid (n L q : Nat)
    (grid : ∀ j, j<L → q ∣ h 1 (n+j)) :
    ∀ k, k ≤ L+1 → nthPrime (n+1+k) % q =
      (nthPrime (n+1) + k*(2*h1 n)) % q := by
  have gaps (j : Nat) (hj : j≤L) : h1 (n+j) % q = h1 n % q := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hz := grid j (by omega)
      change q ∣ absDiff (h1 (n+j)) (h1 (n+j+1)) at hz
      let x := h1 (n+j)
      let y := h1 (n+j+1)
      change q ∣ (x-y)+(y-x) at hz
      have he : y%q=x%q := by
        by_cases hxy : x≤y
        · rw [Nat.sub_eq_zero_of_le hxy, Nat.zero_add] at hz
          obtain ⟨u,hu⟩ := hz
          have e : y=x+q*u := by omega
          simp [e]
        · rw [Nat.sub_eq_zero_of_le (by omega : y≤x), Nat.add_zero] at hz
          obtain ⟨u,hu⟩ := hz
          have e : x=y+q*u := by omega
          simp [e]
      exact he.trans (ih (by omega))
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have he := prime_tail_half 0 (n+k)
    have hi := nthPrime_lt_succ (n+k+1)
    change absDiff (nthPrime (n+k+1)) (nthPrime (n+k+2)) = 2*h1 (n+k) at he
    change nthPrime (n+k+1) < nthPrime (n+k+2) at hi
    unfold absDiff at he
    have eq : nthPrime (n+1+(k+1)) = nthPrime (n+1+k) + 2*h1 (n+k) := by
      rw [show n+1+(k+1)=n+k+2 by omega, show n+1+k=n+k+1 by omega]
      omega
    have hg := congrArg (fun z => (2*z)%q) (gaps k (by omega))
    simp only [Nat.mul_mod_mod] at hg
    rw [eq, Nat.add_mod _ (2*h1 (n+k)), ih (by omega), hg, ← Nat.add_mod,
      Nat.succ_mul k (2*h1 n), Nat.add_assoc]

/-- The residue permutation used by both the prime-grid bound and finite prefix graft. -/
theorem prime_grid_hit (A B q r : Nat) (hq : IsPrime q) (unit : ¬q ∣ B) (hr : r<q) :
    ∃ j, j<q ∧ (A+j*B)%q=r := by
  have co : Nat.Coprime q B := by
    rcases hq.2 (Nat.gcd q B) (Nat.gcd_dvd_left ..) with eq|eq
    · exact eq
    · exact False.elim (unit (eq ▸ Nat.gcd_dvd_right q B))
  let R := (List.range q).map (fun j => (A+j*B)%q)
  have nd : R.Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j _ hj hij
    simp only [R, List.length_map, List.length_range] at hj
    simp only [R, List.getElem_map, List.getElem_range]
    intro same
    obtain ⟨u,v,eq⟩ := Nat.mod_eq_mod_iff.mp same
    have ed : (j-i)*B + v*q = u*q := by
      rw [Nat.mul_sub_right_distrib]
      have := Nat.mul_le_mul_right B (show i≤j by omega)
      omega
    have hd : q ∣ (j-i)*B := (Nat.dvd_add_iff_left (Nat.dvd_mul_left q v)).mpr
      (ed ▸ Nat.dvd_mul_left q u)
    have bound := Nat.le_of_dvd (by omega : 0<j-i) (co.dvd_of_dvd_mul_right hd)
    omega
  apply Classical.byContradiction
  intro hn
  have incl : R ⊆ (List.range q).erase r := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    exact List.nodup_range.mem_erase_iff.mpr
      ⟨fun e => hn ⟨j,List.mem_range.mp hj,e⟩, List.mem_range.mpr (Nat.mod_lt _ (by have := hq.1; omega))⟩
  have hsize := nd.length_le_of_subset incl
  rw [List.length_erase_of_mem (List.mem_range.mpr hr)] at hsize
  simp only [R, List.length_map, List.length_range] at hsize
  omega

/-- Past the small prime exception, a nonconstant modular grid has at most
q−1 prime positions. A length-L block at depth one uses L+2 such positions. -/
theorem prime_grid_length (n L q : Nat) (hq : IsPrime q) (past : q < nthPrime (n+1))
    (unit : ¬q ∣ 2*h1 n) (grid : ∀ j, j<L → q ∣ h 1 (n+j)) :
    L+2 < q := by
  obtain ⟨j,hj,hit⟩ := prime_grid_hit (nthPrime (n+1)) (2*h1 n) q 0 hq unit (by have := hq.1; omega)
  apply Classical.byContradiction
  intro hn
  have e := prime_grid n L q grid j (by omega)
  have hp := (nthPrime_prime (n+1+j)).2 q (Nat.dvd_of_mod_eq_zero (e.trans hit))
  have bound : nthPrime (n+1) ≤ nthPrime (n+1+j) := by
    by_cases hj0 : j=0
    · simp [hj0]
    · exact Nat.le_of_lt (nthPrime_strict (by omega))
  have := hq.1
  omega

/-- Any even block at any half-gap depth forces a dyadic period in the
original indexed odd-prime residues modulo four, throughout the exact cone. -/
theorem even_block_prime_period (s i m : Nat) (depth : s+1 ≤ 2^m)
    (even : ∀ j, j ≤ 2^m-(s+1) → h s (i+j)%2 = 0) :
    nthPrime (i+1) % 4 = nthPrime (i+2^m+1) % 4 := by
  let t := 2^m-(s+1)
  have prop (w k : Nat) (bound : w+k ≤ t) : h (s+w) (i+k)%2=0 := by
    induction w generalizing k with
    | zero => exact even k (by omega)
    | succ w ih =>
      change absDiff (h (s+w) (i+k)) (h (s+w) (i+k+1)) %2 = 0
      rw [absDiff_bit, ih k (by omega),
        show i+k+1=i+(k+1) by omega, ih (k+1) (by omega)]
  have result := prop t 0 (by omega)
  rw [Nat.add_zero, show s+t=2^m-1 by dsimp [t]; omega, mersenne_halfRow_bit] at result
  have hp := prime_tail_odd i
  have hq := prime_tail_odd (i+2^m)
  unfold primeColor at result
  omega

/-- A depth-(s+1) block and its left edge descend to one residue grid
on the underlying consecutive primes. The depth contributes to the bound. -/
theorem prime_jet_length (s n L q : Nat) (hq : IsPrime q) (past : q < nthPrime (n+1))
    (unit : ¬q ∣ 2*h1 n) (edge : ∀ t, 1≤t → t≤s → q ∣ h t n)
    (block : ∀ j, j<L → q ∣ h (s+1) (n+j)) : L+s+2 < q := by
  induction s generalizing L with
  | zero => exact prime_grid_length n L q hq past unit block
  | succ s ih =>
    have down (j : Nat) (hj : j<L+1) : q ∣ h (s+1) (n+j) := by
      induction j with
      | zero => exact edge (s+1) (by omega) (by omega)
      | succ j ihj =>
        have ha := ihj (by omega)
        have hd := block j (by omega)
        change q ∣ absDiff (h (s+1) (n+j)) (h (s+1) (n+j+1)) at hd
        let x := h (s+1) (n+j)
        let y := h (s+1) (n+j+1)
        change q ∣ x at ha
        change q ∣ x-y+(y-x) at hd
        change q ∣ y
        by_cases hxy : x≤y
        · rw [Nat.sub_eq_zero_of_le hxy, Nat.zero_add] at hd
          simpa [Nat.sub_add_cancel hxy] using Nat.dvd_add hd ha
        · have hyx : y≤x := by omega
          rw [Nat.sub_eq_zero_of_le hyx, Nat.add_zero] at hd
          exact (Nat.dvd_sub_iff_right hyx ha).mp hd
    have bound := ih (L+1) (fun t ht hk => edge t ht (by omega)) down
    omega

end Conjecture.ShallowPrimes
