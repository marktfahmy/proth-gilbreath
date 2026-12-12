import Conjecture.PrimeWitnessData
import Conjecture.PrimeAttainment

namespace Conjecture.PrimeMaximum

open PrimeCertificates PrimeWitnessData PrimeAttainment

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem recorded_primes : ∀ n ∈ records.map Record.n, IsPrime n := by
  have checked : checkTable records [2] = true := by decide +kernel
  intro n h
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  exact table_primes records [2] (by intro q hq; simp at hq; subst q; decide) checked p hp

private theorem read_constellation (L b span : Nat) (o f : List Nat) (start : 7<b)
    (zero : o[0]! = 0) (width : ∀ j : Fin (L+2), o[j.val]!≤span)
    (selected : ∀ j : Fin (L+2), b+o[j.val]!∈records.map Record.n)
    (steps : ∀ j : Fin (L+1), o[j.val]!<o[j.val+1]! ∧ o[j.val+1]!-o[j.val]!≤10)
    (missing : ∀ j : Fin (L+1), ∀ u : Fin (span+1), o[j.val]!<u.val → u.val<o[j.val+1]! →
      1<f[u.val]! ∧ f[u.val]!<b+u.val ∧ (b+u.val)%f[u.val]! = 0)
    (shape : ∀ j : Fin L,
      let v := absDiff ((o[j.val+1]!-o[j.val]!)/2) ((o[j.val+2]!-o[j.val+1]!)/2)
      v=0 ∨ v=2) :
    ∃ i, nthPrime (i+1)=b ∧ PrimeWindow 2 L i := by
  let p := fun j : Nat => b+o[j]!
  obtain ⟨i,atPrime⟩ := prime_window_index p L (by dsimp [p]; omega)
    (fun j hj => recorded_primes _ (selected ⟨j,by omega⟩))
    (fun j hj => Nat.add_lt_add_left (steps ⟨j,by omega⟩).1 b) (by
      intro j hj z lo hi
      dsimp [p] at lo hi
      let u := z-b
      have le : o[j+1]!≤span := width ⟨j+1,by omega⟩
      obtain ⟨large,small,divide⟩ := missing ⟨j,by omega⟩ ⟨u,by dsimp [u]; omega⟩
        (by dsimp [u]; omega) (by dsimp [u]; omega)
      have eq : b+u=z := by dsimp [u]; omega
      intro prime
      rw [eq] at small divide
      rcases prime.2 _ (Nat.dvd_of_mod_eq_zero divide) with e|e <;> omega)
  have root : nthPrime (i+1)=b := by
    have here := atPrime 0 (by omega)
    change nthPrime (i+1) = b+o[0]! at here
    rwa [zero,Nat.add_zero] at here
  have gap (j : Nat) (hj : j≤L) :
      nthPrime (i+j+2)-nthPrime (i+j+1)=o[j+1]!-o[j]! := by
    rw [show i+j+2=i+1+(j+1) by omega, show i+j+1=i+1+j by omega,
      atPrime (j+1) (by omega),atPrime j (by omega)]
    exact Nat.add_sub_add_left _ _ _
  refine ⟨i,root,by omega,fun j hj => (gap j hj) ▸ (steps ⟨j,by omega⟩).2,?_⟩
  intro j hj
  change absDiff (h1 (i+j)) (h1 (i+j+1))=0 ∨ absDiff (h1 (i+j)) (h1 (i+j+1))=2
  unfold h1
  rw [gap j (by omega),show i+j+1=i+(j+1) by omega,gap (j+1) (by omega)]
  exact shape ⟨j,hj⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
/-- Two consecutive-prime tuples attaining twelve and thirteen cells. -/
theorem amplitude_two_witnesses :
    (∃ i, nthPrime (i+1)=27630965683241 ∧ PrimeWindow 2 12 i) ∧
    (∃ i, nthPrime (i+1)=6632916981877831 ∧ PrimeWindow 2 13 i) := by
  constructor
  · exact read_constellation 12 base12 78 offsets12 divisors12 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact read_constellation 13 base13 88 offsets13 divisors13 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Exact maximum for every amplitude other than one on cap-10 canonical
prime windows beginning above seven. The bound for amplitude two is attained. -/
theorem exact_prime_lengths (D L : Nat) (hD : D≠1) :
    (∃ i, PrimeWindow D L i) ↔ L≤ShallowWheel.cutoff D := by
  by_cases two : D=2
  · subst D
    constructor
    · rintro ⟨i,w⟩
      exact ShallowWheel.prime_shallow_block_bound 2 L i (by decide) w.1 w.2.1 w.2.2
    · intro le
      change L≤13 at le
      obtain ⟨i,_,w⟩ := amplitude_two_witnesses.2
      exact ⟨i,w.1,fun j hj => w.2.1 j (by omega),fun j hj => w.2.2 j (by omega)⟩
  · exact canonical_sharp_lengths.1 D L hD two

end Conjecture.PrimeMaximum
