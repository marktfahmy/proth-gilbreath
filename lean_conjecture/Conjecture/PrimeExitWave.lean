import Conjecture.PrimeCertificates
import Conjecture.PrimeAttainment

namespace Conjecture.PrimeExitWave

/-- The two residue classes represented by an integer and its negative. -/
def SignedResidue (D e x : Nat) : Prop :=
  (D : Int) ∣ (x : Int)-(e : Int) ∨ (D : Int) ∣ (x : Int)+(e : Int)

private theorem absDiff_dvd (D x y : Nat) (hx : D∣x) (hy : D∣y) :
    D∣absDiff x y := by
  unfold absDiff
  exact Nat.dvd_add (Nat.dvd_sub hx hy) (Nat.dvd_sub hy hx)

private theorem triangle_dvd (a : Nat → Nat) (D t j : Nat)
    (all : ∀ i, i≤t → D∣a (j+i)) : D∣d a t j := by
  induction t generalizing j with
  | zero => simpa [d] using all 0 (by omega)
  | succ t ih =>
    change D∣absDiff (d a t j) (d a t (j+1))
    apply absDiff_dvd
    · exact ih j (fun i hi => all i (by omega))
    · exact ih (j+1) (fun i hi => by simpa [Nat.add_assoc,Nat.add_comm 1 i] using all (i+1) (by omega))

private theorem orbit_step (D e x y : Nat) (hx : D∣x) (hy : SignedResidue D e y) :
    SignedResidue D e (absDiff x y) := by
  have hx' : (D : Int) ∣ (x : Int) := Int.natCast_dvd_natCast.mpr hx
  unfold SignedResidue at hy ⊢
  by_cases hxy : x≤y
  · have eq : ((absDiff x y : Nat) : Int) = (y : Int)-(x : Int) := by unfold absDiff; omega
    rw [eq]
    rcases hy with hy | hy
    · left
      have v := Int.dvd_sub hy hx'
      rwa [show ((y : Int)-(e : Int))-(x : Int)=(y : Int)-(x : Int)-(e : Int) by omega] at v
    · right
      have v := Int.dvd_sub hy hx'
      rwa [show ((y : Int)+(e : Int))-(x : Int)=(y : Int)-(x : Int)+(e : Int) by omega] at v
  · have eq : ((absDiff x y : Nat) : Int) = (x : Int)-(y : Int) := by unfold absDiff; omega
    rw [eq]
    rcases hy with hy | hy
    · right
      have v := Int.dvd_sub hx' hy
      rwa [show ((x : Int)-((y : Int)-(e : Int)))=(x : Int)-(y : Int)+(e : Int) by omega] at v
    · left
      have v := Int.dvd_sub hx' hy
      rwa [show ((x : Int)-((y : Int)+(e : Int)))=(x : Int)-(y : Int)-(e : Int) by omega] at v

/-- An exit value on the right of L entries divisible by D propagates its
signed residue along the full descending-index diagonal. -/
theorem right_exit_wave (a : Nat → Nat) (D j L : Nat)
    (run : ∀ i, i<L → D∣a (j+i)) :
    ∀ t, t≤L → SignedResidue D (a (j+L)) (d a t (j+L-t)) := by
  intro t
  induction t with
  | zero => intro _; unfold SignedResidue; left; simp [d]
  | succ t ih =>
    intro ht
    change SignedResidue D _ (absDiff _ _)
    apply orbit_step
    · apply triangle_dvd
      intro i hi
      have eq : j+L-(t+1)+i = j+(L-(t+1)+i) := by omega
      rw [eq]
      exact run _ (by omega)
    · rw [show j+L-(t+1)+1=j+L-t by omega]
      exact ih (by omega)

/-- Canonical consecutive odd-prime gaps are twice the half-gap. -/
private theorem canonical_gap (i : Nat) :
    nthPrime (i+2)=nthPrime (i+1)+2*h1 i := by
  have e := prime_tail_half 0 i
  have lt := nthPrime_lt_succ (i+1)
  change absDiff (nthPrime (i+1)) (nthPrime (i+2))=2*h1 i at e
  change nthPrime (i+1)<nthPrime (i+2) at lt
  unfold absDiff at e
  omega

/-- An actual run of consecutive primes in residue class 23 mod 30,
followed by a prime of another class, forces every exit-diagonal half-gap
cell to be at least two. -/
theorem canonical_exit_wave_23 (j L : Nat)
    (start : 5<nthPrime (j+1))
    (run : ∀ i, i≤L → nthPrime (j+i+1)%30=23)
    (exit : nthPrime (j+L+2)%30≠23) :
    ∀ t, t≤L → 2≤h t (j+L-t) := by
  have divisible (i : Nat) (hi : i<L) : 15∣h1 (j+i) := by
    have a := run i (by omega)
    have b := run (i+1) (by omega)
    have c := canonical_gap (j+i)
    rw [show j+(i+1)+1=j+i+2 by omega] at b
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have a := run L (by omega)
  have gap := canonical_gap (j+L)
  have big : 5<nthPrime (j+L+2) := by
    have := nthPrime_strict (show j+1<j+L+2 by omega)
    omega
  have no3 : nthPrime (j+L+2)%3≠0 := by
    intro z
    have := (nthPrime_prime (j+L+2)).2 3 (Nat.dvd_of_mod_eq_zero z)
    omega
  have no5 : nthPrime (j+L+2)%5≠0 := by
    intro z
    have := (nthPrime_prime (j+L+2)).2 5 (Nat.dvd_of_mod_eq_zero z)
    omega
  have e0 : h1 (j+L)%15≠0 := by omega
  have e1 : h1 (j+L)%15≠1 := by omega
  have e14 : h1 (j+L)%15≠14 := by omega
  intro t ht
  have w := right_exit_wave h1 15 j L divisible t ht
  change SignedResidue 15 (h1 (j+L)) (h t (j+L-t)) at w
  unfold SignedResidue at w
  rcases w with ⟨k,hk⟩ | ⟨k,hk⟩ <;> omega


/-- Extract a four-gap canonical window from checked prime and composite data. -/
private theorem certified_four_gaps
    (b width : Nat) (offsets divisors : List Nat) (certs : List PrimeCertificates.Record)
    (large : 7<b) (first : offsets[0]! = 0)
    (ok : PrimeCertificates.checkTable certs [2]=true)
    (sites : ∀ j : Fin 5, (b+offsets[j.val]!)∈certs.map (·.n))
    (order : ∀ j : Fin 4, offsets[j.val]!<offsets[j.val+1]!)
    (inside : ∀ j : Fin 5, offsets[j.val]!≤width)
    (composite : ∀ j : Fin 4, ∀ z : Fin (width+1),
      offsets[j.val]!<z.val → z.val<offsets[j.val+1]! →
      1<divisors[z.val]! ∧ divisors[z.val]!<b+z.val ∧ divisors[z.val]!∣b+z.val) :
    ∃ i, nthPrime (i+1)=b ∧
      ∀ j, j<4 → h1 (i+j)=(offsets[j+1]!-offsets[j]!)/2 := by
  let p := fun (j : Nat) => b+offsets[j]!
  have primes := PrimeCertificates.table_primes certs [2]
    (by intro q hq; have eq : q=2 := by simpa using hq
        rw [eq]; decide) ok
  obtain ⟨i,atSite⟩ := PrimeAttainment.prime_window_index p 3
    (by dsimp [p]; omega)
    (by
      intro j hj
      obtain ⟨c,hc,e⟩ := List.mem_map.mp (sites ⟨j,by omega⟩)
      change IsPrime (b+offsets[j]!)
      rw [← e]
      exact primes c hc)
    (by intro j hj; dsimp [p]; have hh := order ⟨j,by omega⟩
        change offsets[j]!<offsets[j+1]! at hh
        omega)
    (by
      intro j hj z lo hi hz
      have ub : offsets[j+1]!≤width := inside ⟨j+1,by omega⟩
      dsimp [p] at lo hi
      have eq : b+(z-b)=z := by omega
      have ⟨a,c,div⟩ := composite ⟨j,by omega⟩ ⟨z-b,by omega⟩
        (by dsimp; omega) (by dsimp; omega)
      rw [eq] at c div
      have := hz.2 _ div
      omega)
  refine ⟨i,?_,?_⟩
  · have eq := atSite 0 (by omega)
    change nthPrime (i+1)=b+offsets[0]! at eq
    rw [first,Nat.add_zero] at eq
    exact eq
  · intro j hj
    unfold h1
    rw [show i+j+1=i+1+j by omega, show i+j+2=i+1+(j+1) by omega,
      atSite j (by omega),atSite (j+1) (by omega)]
    dsimp [p]
    rw [Nat.add_sub_add_left]

private def exitCertsA : List PrimeCertificates.Record := [
  ⟨3,2,[2]⟩, ⟨5,2,[2, 2]⟩, ⟨7,3,[2, 3]⟩,
  ⟨11,2,[2, 5]⟩, ⟨13,2,[2, 2, 3]⟩, ⟨17,3,[2, 2, 2, 2]⟩,
  ⟨31,3,[2, 3, 5]⟩, ⟨41,6,[2, 2, 2, 5]⟩, ⟨43,3,[2, 3, 7]⟩,
  ⟨53,2,[2, 2, 13]⟩, ⟨71,7,[2, 5, 7]⟩, ⟨73,5,[2, 2, 2, 3, 3]⟩,
  ⟨79,3,[2, 3, 13]⟩, ⟨137,3,[2, 2, 2, 17]⟩, ⟨317,2,[2, 2, 79]⟩,
  ⟨739,3,[2, 3, 3, 41]⟩, ⟨3943,3,[2, 3, 3, 3, 73]⟩, ⟨8713,5,[2, 2, 2, 3, 3, 11, 11]⟩,
  ⟨135043,2,[2, 3, 71, 317]⟩, ⟨540173,2,[2, 2, 135043]⟩, ⟨1080347,2,[2, 540173]⟩,
  ⟨1080353,3,[2, 2, 2, 2, 2, 7, 7, 13, 53]⟩, ⟨1080383,5,[2, 137, 3943]⟩, ⟨1080413,2,[2, 2, 31, 8713]⟩,
  ⟨1080419,2,[2, 17, 43, 739]⟩]
private def exitDivisorsA : List Nat := [0, 2, 59, 2, 3, 2, 0, 2, 5, 2, 3, 2, 7, 2, 937, 2, 3, 2, 5, 2, 17, 2, 3, 2, 61, 2, 7, 2, 3, 2, 541, 2, 23, 2, 3, 2, 0, 2, 5, 2, 3, 2, 47, 2, 13, 2, 3, 2, 5, 2, 19, 2, 3, 2, 7, 2, 241, 2, 3, 2, 71, 2, 11, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0]

private def exitCertsB : List PrimeCertificates.Record := [
  ⟨3,2,[2]⟩, ⟨5,2,[2, 2]⟩, ⟨7,3,[2, 3]⟩,
  ⟨11,2,[2, 5]⟩, ⟨13,2,[2, 2, 3]⟩, ⟨17,3,[2, 2, 2, 2]⟩,
  ⟨23,5,[2, 11]⟩, ⟨29,2,[2, 2, 7]⟩, ⟨59,2,[2, 29]⟩,
  ⟨67,2,[2, 3, 11]⟩, ⟨151,6,[2, 3, 5, 5]⟩, ⟨1021,10,[2, 2, 3, 5, 17]⟩,
  ⟨1051,7,[2, 3, 5, 5, 7]⟩, ⟨1093,5,[2, 2, 3, 7, 13]⟩, ⟨2311,3,[2, 3, 5, 7, 11]⟩,
  ⟨4373,2,[2, 2, 1093]⟩, ⟨18919,3,[2, 3, 3, 1051]⟩, ⟨69763,2,[2, 3, 7, 11, 151]⟩,
  ⟨318919,6,[2, 3, 23, 2311]⟩, ⟨1116209,3,[2, 2, 2, 2, 69763]⟩, ⟨4464881,3,[2, 2, 2, 2, 5, 7, 7, 17, 67]⟩,
  ⟨8929667,2,[2, 1021, 4373]⟩, ⟨8929673,3,[2, 2, 2, 1116209]⟩, ⟨8929733,2,[2, 2, 7, 318919]⟩,
  ⟨8929763,2,[2, 4464881]⟩, ⟨8929769,3,[2, 2, 2, 59, 18919]⟩]
private def exitDivisorsB : List Nat := [0, 2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 11, 2, 23, 2, 3, 2, 5, 2, 13, 2, 3, 2, 37, 2, 67, 2, 3, 2, 7, 2, 439, 2, 3, 2, 1583, 2, 5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, 2251, 2, 3, 2, 83, 2, 11, 2, 3, 2, 23, 2, 61, 2, 3, 2, 0, 2, 5, 2, 3, 2, 7, 2, 71, 2, 3, 2, 5, 2, 2621, 2, 3, 2, 127, 2, 7, 2, 3, 2, 239, 2, 41, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- The first fold outside a same-class run depends on its interior phase:
identical entering and exiting half-gaps and interior run lengths can yield
different outputs on actual consecutive primes. -/
theorem canonical_exit_fold_comparison :
    (∃ i, nthPrime (i+1)=1080347 ∧
      [h1 i,h1 (i+1),h1 (i+2),h1 (i+3)]=[3,15,15,3] ∧ h 3 i=0) ∧
    (∃ i, nthPrime (i+1)=8929667 ∧
      [h1 i,h1 (i+1),h1 (i+2),h1 (i+3)]=[3,30,15,3] ∧ h 3 i=9) := by
  obtain ⟨i,anchor,word⟩ := certified_four_gaps 1080347 72 [0,6,36,66,72]
    exitDivisorsA exitCertsA (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  obtain ⟨j,anchor',word'⟩ := certified_four_gaps 8929667 102 [0,6,66,96,102]
    exitDivisorsB exitCertsB (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have a0 : h1 i=3 := by simpa using word 0 (by decide)
  have a1 : h1 (i+1)=15 := by simpa using word 1 (by decide)
  have a2 : h1 (i+2)=15 := by simpa using word 2 (by decide)
  have a3 : h1 (i+3)=3 := by simpa using word 3 (by decide)
  have b0 : h1 j=3 := by simpa using word' 0 (by decide)
  have b1 : h1 (j+1)=30 := by simpa using word' 1 (by decide)
  have b2 : h1 (j+2)=15 := by simpa using word' 2 (by decide)
  have b3 : h1 (j+3)=3 := by simpa using word' 3 (by decide)
  refine ⟨⟨i,anchor,by rw [a0,a1,a2,a3],?_⟩,⟨j,anchor',by rw [b0,b1,b2,b3],?_⟩⟩
  · simp only [h,d,Nat.add_assoc,a0,a1,a2,a3]
    decide
  · simp only [h,d,Nat.add_assoc,b0,b1,b2,b3]
    decide

end Conjecture.PrimeExitWave
