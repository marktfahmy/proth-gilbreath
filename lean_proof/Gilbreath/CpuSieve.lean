import Gilbreath.PrimeFactors

namespace Gilbreath.CpuSieve

/-- Literal remainder branch in both host odd sieves. -/
def firstMultiple (p lo : Nat) : Nat :=
  if lo%p=0 then lo else lo+p-lo%p

theorem firstMultiple_bounds (p lo : Nat) (hp : 0<p) :
    lo ≤ firstMultiple p lo ∧ firstMultiple p lo < lo+p := by
  have hm := Nat.mod_lt lo hp
  unfold firstMultiple
  split <;> omega

theorem firstMultiple_divisible (p lo : Nat) : p ∣ firstMultiple p lo := by
  unfold firstMultiple
  split
  · exact Nat.dvd_of_mod_eq_zero ‹lo%p=0›
  · have he : lo+p-lo%p = p*(lo/p+1) := by
      have hd := Nat.mod_add_div lo p
      rw [Nat.mul_add, Nat.mul_one]
      omega
    exact ⟨lo/p+1, he⟩

theorem firstMultiple_le (p lo n : Nat) (hp : 0<p) (hl : lo≤n) (hd : p ∣ n) :
    firstMultiple p lo ≤ n := by
  have hb := firstMultiple_bounds p lo hp
  by_cases h : firstMultiple p lo ≤ n
  · exact h
  · have hdiv := Nat.dvd_sub (firstMultiple_divisible p lo) hd
    have hh := Nat.le_of_dvd (by omega : 0<firstMultiple p lo-n) hdiv
    omega

/-- Source p*p lower bound and round-up to an odd multiple. -/
def oddStart (p lo : Nat) : Nat :=
  if p*p < lo then
    let start := firstMultiple p lo
    if start%2=0 then start+p else start
  else p*p

theorem oddStart_spec (p lo : Nat) (hp : p%2=1) :
    lo ≤ oddStart p lo ∧ p*p ≤ oddStart p lo ∧
    p ∣ oddStart p lo ∧ (oddStart p lo)%2=1 := by
  have hp0 : 0<p := by omega
  have hb := firstMultiple_bounds p lo hp0
  have hd := firstMultiple_divisible p lo
  unfold oddStart
  split
  · rename_i hs
    dsimp only
    split
    · rename_i he
      refine ⟨by omega, by omega, Nat.dvd_add hd (Nat.dvd_refl p), ?_⟩
      simp [Nat.add_mod, hp, he]
    · rename_i he
      exact ⟨hb.1, by omega, hd, by omega⟩
  · rename_i hs
    refine ⟨by omega, by omega, Nat.dvd_mul_right p p, ?_⟩
    simp [Nat.mul_mod, hp]

theorem oddStart_le (p lo n : Nat) (hp : p%2=1) (hn : n%2=1)
    (hl : lo≤n) (hs : p*p≤n) (hd : p ∣ n) : oddStart p lo ≤ n := by
  have hp0 : 0<p := by omega
  have hm := firstMultiple_le p lo n hp0 hl hd
  have hdm := firstMultiple_divisible p lo
  unfold oddStart
  split
  · dsimp only
    split
    · rename_i he
      have hne : firstMultiple p lo≠n := by intro h; rw [h] at he; omega
      have hdiv := Nat.dvd_sub hd hdm
      have hh := Nat.le_of_dvd (by omega : 0<n-firstMultiple p lo) hdiv
      omega
    · exact hm
  · exact hs

theorem odd_multiples_difference (p a b : Nat) (hp : p%2=1)
    (ha : a%2=1) (hb : b%2=1) (hab : a≤b) (hpa : p ∣ a) (hpb : p ∣ b) :
    ∃ k, b=a+2*p*k := by
  obtain ⟨q, hq⟩ := Nat.dvd_sub hpb hpa
  have he : (b-a)%2=0 := by omega
  rw [hq, Nat.mul_mod, hp] at he
  have hq2 : q=2*(q/2) := by omega
  refine ⟨q/2, ?_⟩
  have hprod : b-a=2*p*(q/2) := by
    calc
      b-a = p*q := hq
      _ = p*(2*(q/2)) := congrArg (p*·) hq2
      _ = 2*p*(q/2) := by ac_rfl
  omega

theorem oddStart_enumeration (p lo n : Nat) (hp : p%2=1) :
    (lo≤n ∧ p*p≤n ∧ p ∣ n ∧ n%2=1) ↔
      ∃ k, n=oddStart p lo+2*p*k := by
  have hs := oddStart_spec p lo hp
  constructor
  · rintro ⟨hl, hsq, hd, ho⟩
    exact odd_multiples_difference p (oddStart p lo) n hp hs.2.2.2 ho
      (oddStart_le p lo n hp ho hl hsq hd) hs.2.2.1 hd
  · rintro ⟨k, rfl⟩
    refine ⟨by omega, by omega, Nat.dvd_add hs.2.2.1 ?_, ?_⟩
    · exact ⟨2*k, by ac_rfl⟩
    · simp [Nat.add_mod, Nat.mul_mod, hs.2.2.2]

def setBit (mem : Nat → Bool) (idx : Nat) : Nat → Bool :=
  fun i => if i=idx then true else mem i

/-- Tested increasing-index bit stores; fuel=len suffices for p>0. -/
def markLoop (len p : Nat) : Nat → Nat → (Nat → Bool) → Nat → Bool
  | 0, _, mem => mem
  | fuel+1, idx, mem =>
    if idx<len then markLoop len p fuel (idx+p) (setBit mem idx) else mem

theorem markLoop_exact (len p fuel idx i : Nat) (mem : Nat → Bool) :
    markLoop len p fuel idx mem i = true ↔
      mem i=true ∨ ∃ k, k<fuel ∧ i=idx+p*k ∧ i<len := by
  induction fuel generalizing idx mem with
  | zero => simp [markLoop]
  | succ fuel ih =>
    simp only [markLoop]
    split
    · rename_i hl
      rw [ih]
      simp only [setBit]
      constructor
      · intro h
        rcases h with h | ⟨k, hk, he, hi⟩
        · by_cases he : i=idx
          · exact Or.inr ⟨0, by omega, by simpa using he, by omega⟩
          · exact Or.inl (by simpa [he] using h)
        · right
          refine ⟨k+1, by omega, ?_, hi⟩
          simpa [Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using he
      · intro h
        rcases h with h | ⟨k, hk, he, hi⟩
        · left; split <;> simp_all
        · cases k with
          | zero => left; simp_all
          | succ k =>
            right
            refine ⟨k, by omega, ?_, hi⟩
            simpa [Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using he
    · rename_i hl
      constructor
      · exact Or.inl
      · rintro (h | ⟨k, _, he, hi⟩)
        · exact h
        · omega

theorem markLoop_full (len p idx i : Nat) (hp : 0<p) (mem : Nat → Bool) :
    markLoop len p len idx mem i = true ↔
      mem i=true ∨ ∃ k, i=idx+p*k ∧ i<len := by
  rw [markLoop_exact]
  constructor
  · rintro (h | ⟨k, _, he, hi⟩)
    · exact Or.inl h
    · exact Or.inr ⟨k, he, hi⟩
  · rintro (h | ⟨k, he, hi⟩)
    · exact Or.inl h
    · have hk := Nat.mul_le_mul_right k hp
      simp only [Nat.one_mul] at hk
      exact Or.inr ⟨k, by omega, he, hi⟩

def markPrime (lo len p : Nat) (mem : Nat → Bool) : Nat → Bool :=
  markLoop len p len ((oddStart p lo-lo)/2) mem

theorem markPrime_exact (lo len p i : Nat) (hlo : lo%2=1) (hp : p%2=1)
    (hi : i<len) (mem : Nat → Bool) :
    markPrime lo len p mem i=true ↔ mem i=true ∨
      (p*p≤lo+2*i ∧ p ∣ lo+2*i) := by
  have hs := oddStart_spec p lo hp
  have hd : 2*((oddStart p lo-lo)/2)=oddStart p lo-lo := by omega
  unfold markPrime
  rw [markLoop_full len p _ i (by omega) mem]
  constructor
  · rintro (h | ⟨k, he, _⟩)
    · exact Or.inl h
    · right
      have hv : lo+2*i=oddStart p lo+2*p*k := by
        rw [Nat.mul_assoc]
        omega
      have hh := (oddStart_enumeration p lo (lo+2*i) hp).mpr ⟨k,hv⟩
      exact ⟨hh.2.1,hh.2.2.1⟩
  · rintro (h | ⟨hsq, hdiv⟩)
    · exact Or.inl h
    · obtain ⟨k, hk⟩ := (oddStart_enumeration p lo (lo+2*i) hp).mp
        ⟨by omega,hsq,hdiv,by omega⟩
      right
      refine ⟨k, ?_, hi⟩
      rw [Nat.mul_assoc] at hk
      omega

def markPrimes (lo len : Nat) : List Nat → (Nat → Bool) → Nat → Bool
  | [], mem => mem
  | p::ps, mem => markPrimes lo len ps (markPrime lo len p mem)

theorem markPrimes_exact (lo len i : Nat) (hlo : lo%2=1) (hi : i<len)
    (ps : List Nat) (hps : ∀ p∈ps, p%2=1) (mem : Nat → Bool) :
    markPrimes lo len ps mem i=true ↔
      mem i=true ∨ ∃ p∈ps, p*p≤lo+2*i ∧ p ∣ lo+2*i := by
  induction ps generalizing mem with
  | nil => simp [markPrimes]
  | cons p ps ih =>
    rw [markPrimes, ih (by intro q hq; exact hps q (by simp [hq]))]
    rw [markPrime_exact lo len p i hlo (hps p (by simp)) hi]
    simp only [List.mem_cons, exists_eq_or_imp]
    exact or_assoc

/-- Source extraction: increasing odd indices whose composite bit stayed zero. -/
def extract (lo len : Nat) (mem : Nat → Bool) : List Nat :=
  ((List.range len).filter (fun i => !mem i)).map (fun i => lo+2*i)

theorem marked_iff_composite (lo len i : Nat) (hlo : lo%2=1) (hlo3 : 3≤lo)
    (hi : i<len) (ps : List Nat)
    (sound : ∀ p∈ps, Gilbreath.Problem.Prime p ∧ 2<p)
    (complete : ∀ p, Gilbreath.Problem.Prime p → p%2=1 → p*p≤lo+2*i → p∈ps) :
    markPrimes lo len ps (fun _=>false) i=true ↔
      ¬ Gilbreath.Problem.Prime (lo+2*i) := by
  rw [markPrimes_exact lo len i hlo hi ps
    (by intro p hp; exact Gilbreath.Problem.prime_gt_two_odd (sound p hp).1 (sound p hp).2)]
  simp only [Bool.false_eq_true, false_or]
  constructor
  · rintro ⟨p,hp,hs,hd⟩ hn
    exact (Gilbreath.Problem.prime_iff_no_small_prime_factor _ (by omega)).mp hn
      p (sound p hp).1 hs hd
  · intro hn
    obtain ⟨p,hp,hd,hs⟩ := Gilbreath.Problem.composite_small_prime_factor _ (by omega) hn
    have hodd : p%2=1 := by
      have h2 := hp.1
      by_cases he : p=2
      · subst p
        have hz := Nat.mod_eq_zero_of_dvd hd
        omega
      · exact Gilbreath.Problem.prime_gt_two_odd hp (by omega)
    exact ⟨p,complete p hp hodd hs,hs,hd⟩

/-- The loop-derived bitmap produces exactly the mathematical prime filter.
    The base-prime list's completeness is an explicit upstream obligation. -/
theorem extract_exact (lo len : Nat) (hlo : lo%2=1) (hlo3 : 3≤lo)
    (ps : List Nat)
    (sound : ∀ p∈ps, Gilbreath.Problem.Prime p ∧ 2<p)
    (complete : ∀ p, Gilbreath.Problem.Prime p → p%2=1 →
      p*p<lo+2*len → p∈ps) :
    extract lo len (markPrimes lo len ps (fun _=>false)) =
      ((List.range len).filter
        (fun i => decide (Gilbreath.Problem.Prime (lo+2*i)))).map (fun i=>lo+2*i) := by
  unfold extract
  congr 1
  apply List.filter_congr
  intro i hi
  have hi' : i<len := by simpa using hi
  have he := marked_iff_composite lo len i hlo hlo3 hi' ps sound
    (by intro p hp ho hs; exact complete p hp ho (by omega))
  cases hm : markPrimes lo len ps (fun _=>false) i
  · have hp : Gilbreath.Problem.Prime (lo+2*i) := by
      apply Classical.byContradiction
      intro hn
      have hh := he.mpr hn
      simp [hm] at hh
    simp [hp]
  · have hn := he.mp hm
    simp [hn]

end Gilbreath.CpuSieve
