import Conjecture.ShallowPrimes
import Conjecture.Extremal
import Conjecture.Bridge

namespace Conjecture.JetAmplitude

/-- The edge and block are given at the left position of consecutive odd-prime
half-gaps. Only primes small enough to see a full period are included. -/
structure JetDivisors (qs : List Nat) (s n L : Nat) : Prop where
  distinct : qs.Nodup
  eligible : ∀ q∈qs, IsPrime q ∧ 2 < q ∧ q ≤ L+s+2 ∧ q < nthPrime (n+1)
  edge : ∀ q∈qs, ∀ t, 1 ≤ t → t ≤ s → q ∣ h t n
  block : ∀ q∈qs, ∀ j, j < L → q ∣ h (s+1) (n+j)

/-- All positive half-gaps in the base of the entire block have the product as
a divisor, even when the block contains both zero and positive entries. -/
theorem prime_jet_product {qs : List Nat} {s n L : Nat} (jet : JetDivisors qs s n L)
    (j : Nat) (hj : j ≤ L+s) : qs.prod ∣ h1 (n+j) ∧ qs.prod ≤ h1 (n+j) := by
  have single (q : Nat) (hq : q∈qs) : q ∣ h1 (n+j) := by
    obtain ⟨hp,odd,width,past⟩ := jet.eligible q hq
    have beginDvd : q ∣ 2*h1 n := by
      apply Classical.byContradiction
      intro unit
      exact (Nat.not_lt_of_ge width) (ShallowPrimes.prime_jet_length s n L q hp past unit
        (jet.edge q hq) (jet.block q hq))
    have cop : Nat.Coprime q 2 := by
      rcases hp.2 (q.gcd 2) (Nat.gcd_dvd_left ..) with one|eq
      · exact one
      · have div := Nat.gcd_dvd_right q 2
        rw [eq] at div
        have := Nat.le_of_dvd (by decide : 0<2) div
        omega
    have start := cop.dvd_of_dvd_mul_left beginDvd
    have spread (r W : Nat) (first : q ∣ h r n)
        (dif : ∀ k, k<W → q ∣ h (r+1) (n+k)) :
        ∀ k, k≤W → q ∣ h r (n+k) := by
      intro k hk
      induction k with
      | zero => exact first
      | succ k ih =>
        have left := ih (by omega)
        have diff := dif k (by omega)
        let x := h r (n+k)
        let y := h r (n+(k+1))
        change q ∣ x at left
        change q ∣ (x-y)+(y-x) at diff
        change q ∣ y
        by_cases le : x≤y
        · rw [Nat.sub_eq_zero_of_le le, Nat.zero_add] at diff
          simpa [Nat.sub_add_cancel le] using Nat.dvd_add diff left
        · have le' : y≤x := by omega
          rw [Nat.sub_eq_zero_of_le le', Nat.add_zero] at diff
          exact (Nat.dvd_sub_iff_right le' left).mp diff
    have descend (r W : Nat) (edge : ∀ t, t≤r → q ∣ h t n)
        (top : ∀ k, k<W → q ∣ h (r+1) (n+k)) :
        ∀ k, k≤W+r → q ∣ h1 (n+k) := by
      induction r generalizing W with
      | zero => exact spread 0 W (edge 0 (by omega)) top
      | succ r ih =>
        have down := spread (r+1) W (edge (r+1) (by omega)) top
        intro k hk
        exact ih (W+1) (fun t ht => edge t (by omega)) (fun k hk => down k (by omega)) k (by omega)
    apply descend s L _ (jet.block q hq) j hj
    intro t ht
    cases t with
    | zero => exact start
    | succ t => exact jet.edge q hq (t+1) (by omega) ht
  have collect (ps : List Nat) (nd : ps.Nodup) (prime : ∀ p∈ps, IsPrime p)
      (div : ∀ p∈ps, p ∣ h1 (n+j)) : ps.prod ∣ h1 (n+j) := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
      have hp := prime p (by simp)
      have pair (r : Nat) (hr : r∈ps) : Nat.Coprime p r := by
        rcases hp.2 (p.gcd r) (Nat.gcd_dvd_left ..) with one|eq
        · exact one
        · have rd := Nat.gcd_dvd_right p r
          rw [eq] at rd
          rcases (prime r (by simp [hr])).2 p rd with h|h
          · have := hp.1; omega
          · exact False.elim (fresh (h ▸ hr))
      have copProd (rs : List Nat) (c : ∀ r∈rs, Nat.Coprime p r) : Nat.Coprime p rs.prod := by
        induction rs with
        | nil => exact Nat.coprime_one_right _
        | cons r rs ihr =>
          exact (c r (by simp)).mul_right (ihr (fun t ht => c t (by simp [ht])))
      exact (copProd ps pair).mul_dvd_of_dvd_of_dvd (div p (by simp))
        (ih tail (fun t ht => prime t (by simp [ht])) (fun t ht => div t (by simp [ht])))
  have product := collect qs jet.distinct (fun p hp => (jet.eligible p hp).1) single
  have hpos : 0 < h1 (n+j) := by
    have e := prime_tail_half 0 (n+j)
    have lt := nthPrime_lt_succ (n+j+1)
    change absDiff (nthPrime (n+j+1)) (nthPrime (n+j+2)) = 2*h1 (n+j) at e
    change nthPrime (n+j+1) < nthPrime (n+j+2) at lt
    unfold absDiff at e
    omega
  exact ⟨product,Nat.le_of_dvd hpos product⟩

/-- A top entry D spends at least D units of width above the compulsory
product floor. The large gap occurs inside that entry's own backward cone. -/
theorem prime_jet_amplitude {qs : List Nat} {s n L : Nat} (jet : JetDivisors qs s n L)
    (j : Nat) (hj : j<L) :
    ∃ k, j ≤ k ∧ k ≤ j+s+1 ∧
      2*(qs.prod + h (s+1) (n+j)) ≤ nthPrime (n+k+2) - nthPrime (n+k+1) := by
  let D := h (s+1) (n+j)
  have floor (k : Nat) (hk : k≤L+s) := (prime_jet_product jet k hk).2
  have witness : ∃ k, j≤k ∧ k≤j+s+1 ∧ qs.prod+D ≤ h1 (n+k) := by
    apply Classical.byContradiction
    intro no
    have small (k : Nat) (l : j≤k) (u : k≤j+s+1) : h1 (n+k) < qs.prod+D := by
      exact Nat.lt_of_not_ge (fun c => no ⟨k,l,u,c⟩)
    have bottom := floor j (by omega)
    have upper := small j (by omega) (by omega)
    have pos : 0<D := by omega
    have tip := cone_cap (d h1 1) s (n+j) (D-1) (by
      intro i lo hi
      have p := floor (i-n) (by omega)
      have p' := floor (i-n+1) (by omega)
      have a := small (i-n) (by omega) (by omega)
      have b := small (i-n+1) (by omega) (by omega)
      rw [show n+(i-n)=i by omega] at p a
      rw [show n+(i-n+1)=i+1 by omega] at p' b
      change absDiff (h1 i) (h1 (i+1)) ≤ D-1
      unfold absDiff
      omega)
    rw [← d_restart, Nat.one_add] at tip
    change D ≤ D-1 at tip
    omega
  obtain ⟨k,lo,hi,amp⟩ := witness
  refine ⟨k,lo,hi,?_⟩
  have e := prime_tail_half 0 (n+k)
  have lt := nthPrime_lt_succ (n+k+1)
  change absDiff (nthPrime (n+k+1)) (nthPrime (n+k+2)) = 2*h1 (n+k) at e
  change nthPrime (n+k+1) < nthPrime (n+k+2) at lt
  unfold absDiff at e
  change 2*(qs.prod+D) ≤ _
  omega

/-- Application to nonzero amplitude 105 in a first-difference block. -/
theorem amplitude_105 {n L : Nat} (past : 7<nthPrime (n+1)) (length : 5≤L)
    (block : ∀ j, j<L → h 1 (n+j)=0 ∨ h 1 (n+j)=105)
    (j : Nat) (hj : j<L) (hit : h 1 (n+j)=105) :
    ∃ k, j≤k ∧ k≤j+1 ∧ 420 ≤ nthPrime (n+k+2) - nthPrime (n+k+1) := by
  have jet : JetDivisors [3,5,7] 0 n L := by
    constructor
    · decide
    · intro q hq
      simp at hq
      rcases hq with rfl|rfl|rfl <;> exact ⟨by decide,by decide,by omega,by omega⟩
    · intro q hq t lo hi
      omega
    · intro q hq t ht
      rcases block t ht with e|e <;> rw [e]
      · exact Nat.dvd_zero _
      · simp at hq
        rcases hq with rfl|rfl|rfl <;> decide
  obtain ⟨k,lo,hi,a⟩ := prime_jet_amplitude jet j hj
  rw [hit] at a
  exact ⟨k,lo,hi,a⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- The local ordinary-gap threshold for an actual first-difference value of
three is exactly twelve. Equal gaps of six give a zero below that threshold. -/
theorem amplitude_three_exact :
    (∀ n, h 1 n = 3 →
      ∃ k, k≤1 ∧ 12 ≤ nthPrime (n+k+2) - nthPrime (n+k+1)) ∧
    (h 1 94 = 3 ∧ nthPrime 96 - nthPrime 95 = 6 ∧ nthPrime 97 - nthPrime 96 = 12) ∧
    (h 1 13 = 0 ∧ nthPrime 15 - nthPrime 14 = 6 ∧ nthPrime 16 - nthPrime 15 = 6) := by
  have enumeration : 97 < primeCountBelow 522 ∧ (primesBelow 522)[1]! = 3 ∧
      (primesBelow 522)[2]! = 5 ∧ (primesBelow 522)[3]! = 7 ∧
      (primesBelow 522)[14]! = 47 ∧ (primesBelow 522)[15]! = 53 ∧
      (primesBelow 522)[16]! = 59 ∧ (primesBelow 522)[95]! = 503 ∧
      (primesBelow 522)[96]! = 509 ∧ (primesBelow 522)[97]! = 521 := by decide +kernel
  obtain ⟨size,p3,p5,p7,p47,p53,p59,p503,p509,p521⟩ := enumeration
  have val (i v : Nat) (hi : i≤97) (e : (primesBelow 522)[i]! = v) : nthPrime i=v :=
    (primesBelow_get (X:=522) (by omega : i < primeCountBelow 522)).symm.trans e
  constructor
  · intro n hit
    have past : 3<nthPrime (n+1) := by
      by_cases zero : n=0
      · subst n
        change absDiff ((nthPrime 2-nthPrime 1)/2) ((nthPrime 3-nthPrime 2)/2)=3 at hit
        rw [val 1 3 (by decide) p3,val 2 5 (by decide) p5,val 3 7 (by decide) p7] at hit
        contradiction
      · have := nthPrime_lower (n+1)
        omega
    have jet : JetDivisors [3] 0 n 1 := by
      constructor
      · decide
      · intro q hq
        simp at hq
        subst q
        exact ⟨by decide,by decide,by decide,past⟩
      · intro q hq t lo hi
        omega
      · intro q hq j hj
        simp at hq
        subst q
        have zero : j=0 := by omega
        subst j
        change 3 ∣ h 1 n
        rw [hit]
        exact Nat.dvd_refl _
    obtain ⟨k,_,hi,amp⟩ := prime_jet_amplitude jet 0 (by decide)
    simp only [Nat.add_zero, hit] at amp
    exact ⟨k,hi,amp⟩
  · constructor
    · change absDiff ((nthPrime 96-nthPrime 95)/2) ((nthPrime 97-nthPrime 96)/2)=3 ∧ _
      rw [val 95 503 (by decide) p503,val 96 509 (by decide) p509,val 97 521 (by decide) p521]
      decide
    · change absDiff ((nthPrime 15-nthPrime 14)/2) ((nthPrime 16-nthPrime 15)/2)=0 ∧ _
      rw [val 14 47 (by decide) p47,val 15 53 (by decide) p53,val 16 59 (by decide) p59]
      decide

end Conjecture.JetAmplitude

