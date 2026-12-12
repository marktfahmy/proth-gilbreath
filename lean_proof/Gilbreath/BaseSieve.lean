import Gilbreath.CpuSieve

namespace Gilbreath.BaseSieve
open Gilbreath.Problem Gilbreath.CpuSieve

/-- Small sieve's literal integer-index marking operation j=i*i; j+=2*i. -/
def markSmall (bound p : Nat) (mem : Nat → Bool) : Nat → Bool :=
  markLoop (bound+1) (2*p) (bound+1) (p*p) mem

theorem markSmall_exact (bound p n : Nat) (hp : p%2=1) (hn : n%2=1)
    (hb : n≤bound) (mem : Nat → Bool) :
    markSmall bound p mem n=true ↔ mem n=true ∨ (p*p≤n ∧ p ∣ n) := by
  unfold markSmall
  rw [markLoop_full (bound+1) (2*p) (p*p) n (by omega) mem]
  have hpp : (p*p)%2=1 := by simp [Nat.mul_mod,hp]
  constructor
  · rintro (h | ⟨k, he, _⟩)
    · exact Or.inl h
    · right
      refine ⟨by omega, ?_⟩
      rw [he]
      exact Nat.dvd_add (Nat.dvd_mul_right p p) ⟨2*k,by ac_rfl⟩
  · rintro (h | ⟨hs,hd⟩)
    · exact Or.inl h
    · obtain ⟨k,hk⟩ := odd_multiples_difference p (p*p) n hp hpp hn hs
        (Nat.dvd_mul_right p p) hd
      exact Or.inr ⟨k,hk,by omega⟩

/-- Before testing the next odd i, all and only multiples of smaller odd
    primes at or beyond their squares have been marked. -/
def SmallInvariant (bound i : Nat) (mem : Nat → Bool) : Prop :=
  ∀ n, n%2=1 → n≤bound →
    (mem n=true ↔ ∃ p, Prime p ∧ 2<p ∧ p<i ∧ p*p≤n ∧ p ∣ n)

theorem initial_invariant (bound : Nat) : SmallInvariant bound 3 (fun _=>false) := by
  intro n hn hb
  constructor
  · simp
  · rintro ⟨p,_,hp,hi,_,_⟩
    omega

theorem small_factor_strict (p n : Nat) (hp : 2≤p) (hs : p*p≤n) : p<n := by
  have hm := Nat.mul_le_mul_left p hp
  omega

theorem candidate_prime (bound i : Nat) (hi : 3≤i) (hodd : i%2=1) (hb : i≤bound)
    (mem : Nat → Bool) (inv : SmallInvariant bound i mem) :
    mem i=false ↔ Prime i := by
  have h := inv i hodd hb
  constructor
  · intro hm
    by_cases hp : Prime i
    · exact hp
    · obtain ⟨p,hpp,hd,hs⟩ := composite_small_prime_factor i (by omega) hp
      have hpgt : 2<p := by
        have hp2 := hpp.1
        by_cases he : p=2
        · subst p; have hz := Nat.mod_eq_zero_of_dvd hd; omega
        · omega
      have hm' := h.mpr ⟨p,hpp,hpgt,small_factor_strict p i (by omega) hs,hs,hd⟩
      simp [hm] at hm'
  · intro hp
    cases hm : mem i
    · rfl
    · obtain ⟨p,hpp,_,_,hs,hd⟩ := h.mp hm
      exact False.elim ((prime_iff_no_small_prime_factor i (by omega)).mp hp p hpp hs hd)

def smallStep (bound i : Nat) (mem : Nat → Bool) : Nat → Bool :=
  if mem i then mem else markSmall bound i mem

theorem smallStep_invariant (bound i : Nat) (hi : 3≤i) (hodd : i%2=1)
    (hb : i≤bound) (mem : Nat → Bool) (inv : SmallInvariant bound i mem) :
    SmallInvariant bound (i+2) (smallStep bound i mem) := by
  have hc := candidate_prime bound i hi hodd hb mem inv
  intro n hn hnb
  unfold smallStep
  split
  · rename_i hm
    rw [inv n hn hnb]
    constructor
    · rintro ⟨p,hp,hp2,hpi,hs,hd⟩
      exact ⟨p,hp,hp2,by omega,hs,hd⟩
    · rintro ⟨p,hp,hp2,hpi,hs,hd⟩
      have hpo := prime_gt_two_odd hp hp2
      have hne : p≠i := by
        intro he; subst p
        have hf := hc.mpr hp
        simp [hm] at hf
      exact ⟨p,hp,hp2,by omega,hs,hd⟩
  · rename_i hm
    have hmf : mem i=false := by cases he:mem i <;> simp_all
    have hprime := hc.mp hmf
    rw [markSmall_exact bound i n hodd hn hnb, inv n hn hnb]
    constructor
    · rintro (⟨p,hp,hp2,hpi,hs,hd⟩ | ⟨hs,hd⟩)
      · exact ⟨p,hp,hp2,by omega,hs,hd⟩
      · exact ⟨i,hprime,by omega,by omega,hs,hd⟩
    · rintro ⟨p,hp,hp2,hpi,hs,hd⟩
      have hpo := prime_gt_two_odd hp hp2
      by_cases he:p=i
      · subst p; exact Or.inr ⟨hs,hd⟩
      · exact Or.inl ⟨p,hp,hp2,by omega,hs,hd⟩

/-- Exact odd-candidate loop, including the conditional push_back and updates. -/
def smallLoop (bound : Nat) : Nat → Nat → (Nat → Bool) → List Nat
  | 0, _, _ => []
  | fuel+1, i, mem =>
    if i≤bound then
      (if mem i then [] else [i]) ++ smallLoop bound fuel (i+2) (smallStep bound i mem)
    else []

/-- Prime-filter specification of the same finite odd candidate range. -/
def oddPrimeSpec (bound : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, i =>
    if i≤bound then (if Prime i then [i] else []) ++ oddPrimeSpec bound fuel (i+2)
    else []

theorem smallLoop_exact (bound fuel i : Nat) (hi : 3≤i) (hodd : i%2=1)
    (mem : Nat → Bool) (inv : SmallInvariant bound i mem) :
    smallLoop bound fuel i mem=oddPrimeSpec bound fuel i := by
  induction fuel generalizing i mem with
  | zero => rfl
  | succ fuel ih =>
    simp only [smallLoop,oddPrimeSpec]
    by_cases hb:i≤bound
    · simp only [hb,↓reduceIte]
      rw [ih (i+2) (by omega) (by omega) (smallStep bound i mem)
        (smallStep_invariant bound i hi hodd hb mem inv)]
      have hc := candidate_prime bound i hi hodd hb mem inv
      cases hm:mem i
      · have hp := hc.mp hm; simp [hp]
      · have hn:¬Prime i := by
          intro hp
          have hf := hc.mpr hp
          simp [hm] at hf
        simp [hn]
    · simp [hb]

theorem oddPrimeSpec_mem (bound fuel i n : Nat) (hodd:i%2=1) :
    n∈oddPrimeSpec bound fuel i ↔
      Prime n ∧ n%2=1 ∧ i≤n ∧ n<i+2*fuel ∧ n≤bound := by
  induction fuel generalizing i with
  | zero => simp [oddPrimeSpec]; omega
  | succ fuel ih =>
    simp only [oddPrimeSpec]
    by_cases hb:i≤bound
    · simp only [hb,↓reduceIte,List.mem_append]
      rw [ih (i+2) (by omega)]
      by_cases hp:Prime i
      · simp only [hp,↓reduceIte,List.mem_singleton]
        constructor
        · rintro (he | ⟨hn,ho,hl,hu,hnb⟩)
          · subst n; exact ⟨hp,hodd,by omega,by omega,hb⟩
          · exact ⟨hn,ho,by omega,by omega,hnb⟩
        · rintro ⟨hn,ho,hl,hu,hnb⟩
          by_cases he:n=i
          · exact Or.inl he
          · exact Or.inr ⟨hn,ho,by omega,by omega,hnb⟩
      · simp only [hp,↓reduceIte,List.not_mem_nil,false_or]
        constructor
        · rintro ⟨hn,ho,hl,hu,hnb⟩; exact ⟨hn,ho,by omega,by omega,hnb⟩
        · rintro ⟨hn,ho,hl,hu,hnb⟩
          have hne:n≠i := by intro he; subst n; exact hp hn
          exact ⟨hn,ho,by omega,by omega,hnb⟩
    · simp only [hb,↓reduceIte,List.not_mem_nil]
      constructor
      · exact False.elim
      · rintro ⟨_,_,hl,_,hu⟩; omega

def smallPrimes (bound : Nat) : List Nat :=
  smallLoop bound (bound+1) 3 (fun _=>false)

theorem smallPrimes_mem (bound p : Nat) :
    p∈smallPrimes bound ↔ Prime p ∧ 2<p ∧ p≤bound := by
  unfold smallPrimes
  rw [smallLoop_exact bound (bound+1) 3 (by decide) (by decide)
    (fun _=>false) (initial_invariant bound),oddPrimeSpec_mem bound (bound+1) 3 p (by decide)]
  constructor
  · rintro ⟨hp,_,hl,_,hb⟩; exact ⟨hp,by omega,hb⟩
  · rintro ⟨hp,hl,hb⟩
    exact ⟨hp,prime_gt_two_odd hp hl,by omega,by omega,hb⟩

theorem smallPrimes_sorted (bound : Nat) : (smallPrimes bound).Pairwise (·<·) := by
  have hs : ∀ fuel i, i%2=1 → (oddPrimeSpec bound fuel i).Pairwise (·<·) := by
    intro fuel
    induction fuel with
    | zero => intro i _; simp [oddPrimeSpec]
    | succ fuel ih =>
      intro i ho
      simp only [oddPrimeSpec]
      split
      · split
        · simp only [List.singleton_append,List.pairwise_cons]
          refine ⟨?_,ih (i+2) (by omega)⟩
          intro n hn
          have hb := (oddPrimeSpec_mem bound fuel (i+2) n (by omega)).mp hn
          omega
        · simpa using ih (i+2) (by omega)
      · simp
  unfold smallPrimes
  rw [smallLoop_exact bound (bound+1) 3 (by decide) (by decide)
    (fun _=>false) (initial_invariant bound)]
  exact hs (bound+1) 3 (by decide)

def chunkLength (low high : Nat) : Nat := (high-low)/2+1

theorem takeWhile_square_mem (ps : List Nat) (hs:ps.Pairwise (·<·)) (high n : Nat) :
    n∈ps.takeWhile (fun p=>decide (p*p≤high)) ↔ n∈ps ∧ n*n≤high := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.pairwise_cons] at hs
    by_cases hp:p*p≤high
    · simp only [List.takeWhile,decide_eq_true hp,List.mem_cons]
      rw [ih hs.2]
      constructor
      · rintro (he | ⟨hm,hn⟩)
        · subst n; exact ⟨Or.inl rfl,hp⟩
        · exact ⟨Or.inr hm,hn⟩
      · rintro ⟨he|hm,hn⟩
        · exact Or.inl he
        · exact Or.inr ⟨hm,hn⟩
    · simp only [List.takeWhile,decide_eq_false hp,List.not_mem_nil]
      constructor
      · exact False.elim
      · rintro ⟨hm,hn⟩
        rcases List.mem_cons.mp hm with he|hm
        · subst n; exact hp hn
        · have hh:=hs.1 n hm
          have hmul:=Nat.mul_le_mul (Nat.le_of_lt hh) (Nat.le_of_lt hh)
          omega

/-- Source breaks at the first small prime whose square exceeds high. -/
def chunkPrimes (root high : Nat) : List Nat :=
  (smallPrimes root).takeWhile (fun p=>decide (p*p≤high))

def sieveChunk (root low high : Nat) : List Nat :=
  let len := chunkLength low high
  extract low len (markPrimes low len (chunkPrimes root high) (fun _=>false))

theorem chunk_base_complete (root low high p : Nat) (hlow:low%2=1)
    (hl:low≤high) (hroot:high<(root+1)*(root+1)) (hp:Prime p) (hodd:p%2=1)
    (hs:p*p<low+2*chunkLength low high) : p∈smallPrimes root := by
  have hsqodd:(p*p)%2=1 := by simp [Nat.mul_mod,hodd]
  have hsq:p*p≤high := by unfold chunkLength at hs; omega
  have hpRoot:p≤root := by
    by_cases hh:p≤root
    · exact hh
    · have hm := Nat.mul_le_mul (by omega:root+1≤p) (by omega:root+1≤p)
      omega
  have hp2:=hp.1
  exact (smallPrimes_mem root p).mpr ⟨hp,by omega,hpRoot⟩

theorem sieveChunk_mem (root low high n : Nat) (hlo:low%2=1) (hlo3:3≤low)
    (hl:low≤high) (hroot:high<(root+1)*(root+1)) :
    n∈sieveChunk root low high ↔ Prime n ∧ n%2=1 ∧ low≤n ∧ n≤high := by
  unfold sieveChunk
  rw [extract_exact low (chunkLength low high) hlo hlo3 (chunkPrimes root high)
    (by
      intro p hp
      have hm: p∈smallPrimes root :=
        ((takeWhile_square_mem _ (smallPrimes_sorted root) high p).mp hp).1
      have hh := (smallPrimes_mem root p).mp hm
      exact ⟨hh.1,hh.2.1⟩)
    (by
      intro p hp ho hs
      apply (takeWhile_square_mem _ (smallPrimes_sorted root) high p).mpr
      refine ⟨chunk_base_complete root low high p hlo hl hroot hp ho hs,?_⟩
      have hpo:(p*p)%2=1 := by simp [Nat.mul_mod,ho]
      unfold chunkLength at hs
      omega)]
  simp only [List.mem_map,List.mem_filter,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨i,⟨hi,hp⟩,he⟩
    subst n
    refine ⟨hp,by omega,by omega,?_⟩
    unfold chunkLength at hi
    omega
  · rintro ⟨hp,ho,hln,hnh⟩
    refine ⟨(n-low)/2,⟨?_,?_⟩,?_⟩
    · unfold chunkLength; omega
    · have he:low+2*((n-low)/2)=n := by omega
      simpa [he] using hp
    · omega

/-- Literal segmented generator progression low+=4,194,304. -/
def chunkSpan : Nat := 4194304

def chunks (root limit : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, low =>
    if low≤limit then
      sieveChunk root low (min limit (low+chunkSpan-1)) ++
        chunks root limit fuel (low+chunkSpan)
    else []

theorem chunks_mem (root limit fuel low n : Nat) (hlo:low%2=1) (hlo3:3≤low)
    (hr:limit<(root+1)*(root+1)) :
    n∈chunks root limit fuel low ↔
      Prime n ∧ n%2=1 ∧ low≤n ∧ n<low+chunkSpan*fuel ∧ n≤limit := by
  induction fuel generalizing low with
  | zero => simp [chunks]; omega
  | succ fuel ih =>
    simp only [chunks]
    by_cases hl:low≤limit
    · simp only [hl,↓reduceIte,List.mem_append]
      rw [sieveChunk_mem root low (min limit (low+chunkSpan-1)) n hlo hlo3
        (by unfold chunkSpan; omega) (by omega),
        ih (low+chunkSpan) (by unfold chunkSpan; omega) (by unfold chunkSpan; omega)]
      constructor
      · rintro (⟨hp,ho,hl,hu⟩ | ⟨hp,ho,hl,hu,hlim⟩)
        · refine ⟨hp,ho,hl,?_,by omega⟩; unfold chunkSpan at *; omega
        · refine ⟨hp,ho,?_,?_,hlim⟩ <;> (unfold chunkSpan at *; omega)
      · rintro ⟨hp,ho,hl,hu,hlim⟩
        by_cases hs:n<low+chunkSpan
        · exact Or.inl ⟨hp,ho,hl,by omega⟩
        · refine Or.inr ⟨hp,ho,by omega,?_,hlim⟩
          unfold chunkSpan at *; omega
    · simp only [hl,↓reduceIte,List.not_mem_nil]
      constructor
      · exact False.elim
      · rintro ⟨_,_,hn,_,hm⟩; omega

def generate (root limit : Nat) : List Nat :=
  if limit<2 then [] else [2] ++ chunks root limit (limit+1) 3

theorem generate_mem (root limit n : Nat) (hr:limit<(root+1)*(root+1)) :
    n∈generate root limit ↔ Prime n ∧ n≤limit := by
  unfold generate
  split
  · rename_i hl
    simp only [List.not_mem_nil]
    constructor
    · exact False.elim
    · rintro ⟨hp,hn⟩; have h2:=hp.1; omega
  · rename_i hl
    rw [List.mem_append,chunks_mem root limit (limit+1) 3 n (by decide) (by decide) hr]
    simp only [List.mem_singleton]
    constructor
    · rintro (he | ⟨hp,_,_,_,hn⟩)
      · subst n; exact ⟨by decide,by omega⟩
      · exact ⟨hp,hn⟩
    · rintro ⟨hp,hn⟩
      by_cases he:n=2
      · exact Or.inl he
      · have h2:=hp.1
        refine Or.inr ⟨hp,prime_gt_two_odd hp (by omega),by omega,?_,hn⟩
        unfold chunkSpan; omega

theorem extract_sorted (low len : Nat) (mem : Nat → Bool) :
    (extract low len mem).Pairwise (·<·) := by
  unfold extract
  apply List.Pairwise.map (fun i=>low+2*i) (fun a b (h:a<b)=>by omega)
  apply List.Pairwise.filter
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  simpa using hij

theorem chunks_sorted (root limit fuel low : Nat) (hlo:low%2=1) (hlo3:3≤low)
    (hr:limit<(root+1)*(root+1)) :
    (chunks root limit fuel low).Pairwise (·<·) := by
  induction fuel generalizing low with
  | zero => simp [chunks]
  | succ fuel ih =>
    simp only [chunks]
    split
    · rename_i hl
      apply List.pairwise_append.mpr
      refine ⟨extract_sorted _ _ _, ih (low+chunkSpan)
        (by unfold chunkSpan; omega) (by unfold chunkSpan; omega), ?_⟩
      intro a ha b hb
      have ha' := (sieveChunk_mem root low (min limit (low+chunkSpan-1)) a
        hlo hlo3 (by unfold chunkSpan; omega) (by omega)).mp ha
      have hb' := (chunks_mem root limit fuel (low+chunkSpan) b
        (by unfold chunkSpan; omega) (by unfold chunkSpan; omega) hr).mp hb
      omega
    · simp

theorem generate_sorted (root limit : Nat) (hr:limit<(root+1)*(root+1)) :
    (generate root limit).Pairwise (·<·) := by
  unfold generate
  split
  · simp
  · simp only [List.singleton_append,List.pairwise_cons]
    refine ⟨?_, chunks_sorted root limit (limit+1) 3 (by decide) (by decide) hr⟩
    intro n hn
    have h := (chunks_mem root limit (limit+1) 3 n (by decide) (by decide) hr).mp hn
    omega

/-- Exact list equality, not only membership or a matching prime count. -/
theorem generate_eq_primesBelow (root limit : Nat) (hr:limit<(root+1)*(root+1)) :
    generate root limit=primesBelow (limit+1) := by
  have hs:=generate_sorted root limit hr
  have ht:=primesBelow_ordered (limit+1)
  have hn : (generate root limit).Nodup := hs.imp (by intro a b h; omega)
  have hm : (primesBelow (limit+1)).Nodup := ht.imp (by intro a b h; omega)
  apply List.Perm.eq_of_pairwise (fun a b _ _ h₁ h₂=>by omega) hs ht
  apply (List.perm_ext_iff_of_nodup hn hm).mpr
  intro n
  rw [generate_mem root limit n hr,mem_primesBelow]
  constructor
  · rintro ⟨hp,hn⟩; exact ⟨by omega,hp⟩
  · rintro ⟨hn,hp⟩; exact ⟨hp,by omega⟩

end Gilbreath.BaseSieve
