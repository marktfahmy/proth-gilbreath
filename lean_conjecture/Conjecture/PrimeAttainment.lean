import Conjecture.ShallowWheel
namespace Conjecture.PrimeAttainment

def noFactor (n : Nat) : Nat → Nat → Bool
  | 0, lo => n % lo != 0
  | t+1, lo => noFactor n t lo && noFactor n t (lo+2^t)

def PrimeWindow (D L i : Nat) :=
  7 < nthPrime (i+1) ∧
  (∀ j, j≤L → nthPrime (i+j+2)-nthPrime (i+j+1) ≤ 10) ∧
  ∀ j, j<L → h 1 (i+j)=0 ∨ h 1 (i+j)=D

/-- Identify the canonical indices of an entire consecutive prime word. -/
theorem prime_window_index (p : Nat → Nat) (L : Nat) (start : 7<p 0)
    (hp : ∀ j, j≤L+1 → IsPrime (p j)) (inc : ∀ j, j≤L → p j<p (j+1))
    (next : ∀ j, j≤L → ∀ z, p j<z → z<p (j+1) → ¬IsPrime z) :
    ∃ i, ∀ j, j≤L+1 → nthPrime (i+1+j)=p j := by
  obtain ⟨n,hn⟩ := nthPrime_surjective (hp 0 (by omega))
  cases n with
  | zero => rw [nthPrime_zero] at hn; omega
  | succ i =>
    refine ⟨i,?_⟩
    intro j hj
    induction j with
    | zero => exact hn
    | succ j ih =>
      have prev := ih (by omega)
      have step := nextPrime_spec (nthPrime (i+1+j))
      rw [prev] at step
      change nextPrime (nthPrime (i+1+j))=p (j+1)
      rw [prev]
      apply Nat.le_antisymm (step.2 _ ⟨inc j (by omega),hp _ hj⟩)
      apply Nat.le_of_not_gt
      exact fun lt => next j (by omega) _ step.1.1 lt step.1.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- Eight consecutive primes at 76,855,357 attain the maximum for amplitude
four. The other two witnesses occur in the original prime scan. -/
theorem canonical_witnesses :
    (∃ i, nthPrime (i+1)=76855357 ∧ PrimeWindow 4 6 i ∧ ∀ j, j<6 → h 1 (i+j)=4) ∧
    (∃ i, nthPrime (i+1)=251 ∧ PrimeWindow 0 2 i) ∧
    (∃ i, nthPrime (i+1)=541 ∧ PrimeWindow 2 11 i) := by
  have rangeTest (n t lo : Nat) : noFactor n t lo = true ↔
      ∀ u, lo≤u → u<lo+2^t → ¬u∣n := by
    induction t generalizing lo with
    | zero =>
      simp only [noFactor,bne_iff_ne,Nat.pow_zero]
      constructor
      · intro h u h1 h2
        have e : u=lo := by omega
        subst u
        exact fun hd => h (Nat.mod_eq_zero_of_dvd hd)
      · exact fun h eq => h lo (by omega) (by omega) (Nat.dvd_of_mod_eq_zero eq)
    | succ t ih =>
      simp only [noFactor,Bool.and_eq_true,ih,Nat.pow_succ]
      constructor
      · rintro ⟨l,r⟩ u hu hv
        by_cases h : u<lo+2^t
        · exact l u hu h
        · exact r u (by omega) (by omega)
      · intro h
        exact ⟨fun u a b => h u a (by omega),fun u a b => h u (by omega) (by omega)⟩
  have primeTest (n t : Nat) (hn : 2+2^t ≤ n) (hi : n < (2+2^t)*(2+2^t)) :
      IsPrime n ↔ noFactor n t 2 = true := by
    rw [rangeTest]
    have positive : 0<2^t := Nat.pow_pos (by decide)
    constructor
    · intro p u l r div
      have := p.2 u div; omega
    · intro clean
      refine ⟨by omega,?_⟩
      rintro u ⟨v,prod⟩
      by_cases u1 : u=1
      · exact Or.inl u1
      by_cases v1 : v=1
      · simp [v1] at prod; exact Or.inr prod.symm
      have pos : 0<u*v := by omega
      have uv := Nat.pos_of_mul_pos_left pos
      have vu := Nat.pos_of_mul_pos_right pos
      have a : 2≤u := by omega
      have b : 2≤v := by omega
      have du : u∣n := ⟨v,prod⟩
      have dv : v∣n := ⟨u,prod.trans (Nat.mul_comm _ _)⟩
      by_cases us : u<2+2^t
      · exact False.elim (clean u a us du)
      by_cases vs : v<2+2^t
      · exact False.elim (clean v b vs dv)
      have := Nat.mul_le_mul (Nat.le_of_not_gt us) (Nat.le_of_not_gt vs)
      omega
  let pts (A : List Nat) (j : Nat) := A[j]!
  have readWindow (A : List Nat) (t L D b width : Nat)
      (anchor : pts A 0=b) (above : 7<b)
      (size : 2+2^t ≤ b ∧ b+width < (2+2^t)*(2+2^t))
      (inside : ∀ j : Fin (L+2), b≤pts A j ∧ pts A j≤b+width ∧
        noFactor (pts A j) t 2 = true)
      (next : ∀ j : Fin (L+1), pts A j < pts A (j.val+1) ∧
        pts A (j.val+1)-pts A j ≤ 10 ∧
        ∀ s : Fin (width+1), pts A j < b+s.val → b+s.val < pts A (j.val+1) →
          noFactor (b+s.val) t 2 = false)
      (block : ∀ j : Fin L,
        let u := (pts A (j.val+1)-pts A j)/2
        let v := (pts A (j.val+2)-pts A (j.val+1))/2
        absDiff u v = 0 ∨ absDiff u v = D) :
      ∃ i, nthPrime (i+1)=b ∧ PrimeWindow D L i ∧
        ∀ j, j<L → h 1 (i+j)=absDiff ((pts A (j+1)-pts A j)/2)
          ((pts A (j+2)-pts A (j+1))/2) := by
    have hp (j : Nat) (hj : j<L+2) : IsPrime (pts A j) := by
      obtain ⟨hlo,hhi,h⟩ := inside ⟨j,hj⟩
      change b≤pts A j at hlo
      change pts A j≤b+width at hhi
      exact (primeTest _ t (by omega) (by omega)).mpr h
    obtain ⟨i,atSite⟩ := prime_window_index (pts A) L (anchor ▸ above)
      (fun j hj => hp j (by omega)) (fun j hj => (next ⟨j,by omega⟩).1) (by
        intro j hj z hl hu prime
        have lb : b≤pts A j := (inside ⟨j,by omega⟩).1
        have ub : pts A (j+1)≤b+width := (inside ⟨j+1,by omega⟩).2.1
        have e : b+(z-b)=z := by omega
        have a := (next ⟨j,by omega⟩).2.2 ⟨z-b,by omega⟩
        change pts A j < b+(z-b) → b+(z-b) < pts A (j+1) →
          noFactor (b+(z-b)) t 2 = false at a
        rw [e] at a
        have t1 := a hl hu
        have t2 := (primeTest z t (by omega) (by omega)).mp prime
        simp_all)
    have hn : nthPrime (i+1)=pts A 0 := atSite 0 (by omega)
    have hg (j : Nat) (hj : j≤L) : h1 (i+j)=(pts A (j+1)-pts A j)/2 := by
      unfold h1
      rw [show i+j+2=i+1+(j+1) by omega,show i+j+1=i+1+j by omega,
        atSite (j+1) (by omega),atSite j (by omega)]
    have hd (j : Nat) (hj : j<L) : h 1 (i+j)=absDiff
        ((pts A (j+1)-pts A j)/2) ((pts A (j+2)-pts A (j+1))/2) := by
      change absDiff (h1 (i+j)) (h1 (i+j+1))=_
      rw [hg j (by omega),show i+j+1=i+(j+1) by omega,hg (j+1) (by omega)]
    refine ⟨i,hn.trans anchor,⟨by omega,?_,fun j hj => (hd j hj).symm ▸ block ⟨j,hj⟩⟩, hd⟩
    intro j hj
    rw [show i+j+2=i+1+(j+1) by omega,show i+j+1=i+1+j by omega,
      atSite (j+1) (by omega), atSite j (by omega)]
    exact (next ⟨j,by omega⟩).2.1
  let a := [76855357,76855367,76855369,76855379,76855381,76855391,76855393,76855403]
  obtain ⟨i,e,w,word⟩ := readWindow a 14 6 4 76855357 46 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have allFour : ∀ j : Fin 6, absDiff ((pts a (j.val+1)-pts a j)/2)
      ((pts a (j.val+2)-pts a (j.val+1))/2)=4 := by decide
  let b := [251,257,263,269]
  obtain ⟨j,f,v,_⟩ := readWindow b 5 2 0 251 18 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  let c := [541,547,557,563,569,571,577,587,593,599,601,607,613]
  obtain ⟨l,g,u,_⟩ := readWindow c 5 11 2 541 72 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨⟨i,e,w,fun k hk => (word k hk).trans (allFour ⟨k,hk⟩)⟩,⟨j,f,v⟩,⟨l,g,u⟩⟩

/-- Exact canonical-prime cutoff for every amplitude except one and two,
with a two-cell uncertainty for amplitude two. -/
theorem canonical_sharp_lengths :
    (∀ D L, D≠1 → D≠2 → ((∃ i, PrimeWindow D L i) ↔ L≤ShallowWheel.cutoff D)) ∧
    (∃ i, PrimeWindow 2 11 i) ∧ (∀ i L, PrimeWindow 2 L i → L≤13) := by
  obtain ⟨⟨a,_,wa,_⟩,⟨b,_,wb⟩,⟨c,_,wc⟩⟩ := canonical_witnesses
  refine ⟨?_,⟨c,wc⟩,?_⟩
  · intro D L h1 h2
    constructor
    · rintro ⟨i,p,cap,block⟩
      exact ShallowWheel.prime_shallow_block_bound D L i h1 p cap block
    · intro hl
      by_cases eq : D=4
      · subst D
        change L≤6 at hl
        exact ⟨a,wa.1,fun j hj => wa.2.1 j (by omega),fun j hj => wa.2.2 j (by omega)⟩
      · simp [ShallowWheel.cutoff,h2,eq] at hl
        exact ⟨b,wb.1,fun j hj => wb.2.1 j (by omega),fun j hj =>
          Or.inl ((wb.2.2 j (by omega)).elim id id)⟩
  · intro i L p
    exact ShallowWheel.prime_shallow_block_bound 2 L i (by decide) p.1 p.2.1 p.2.2

end Conjecture.PrimeAttainment
