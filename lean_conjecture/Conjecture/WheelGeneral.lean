import Conjecture.WheelLaw
import Conjecture.WindowCompact

namespace Conjecture.WheelGeneral

open WheelLaw Obstruction

/-- A rooted safe prefix through index m. For m≥1 its first positive entry is 3. -/
structure Safe (a : Nat → Nat) (m : Nat) : Prop where
  root : a 0 = 2
  inc : ∀ i, i < m → a i < a (i+1)
  edge : ∀ t, 1 ≤ t → t ≤ m → d a t 0 = 1

def PrimeSpine : Prop := ∃ a : Nat → Nat, (∀ i, IsPrime (a i)) ∧ ∀ m, Safe a m

def WheelPrefixes : Prop := ∀ k, ∃ a : Nat → Nat, Safe a k ∧
  ∀ i, i ≤ k → Eligible (primorial k) (a i)

def FailureAt (W C m : Nat) : Prop := ∃ a : Nat → Nat, a 0=2 ∧ a 1=3 ∧
  (∀ i, Eligible W (a i)) ∧ (∀ i, a i<a (i+1) ∧ a (i+1)-a i≤C) ∧
  (∀ s, 1≤s → s<m → d a s 0=1) ∧ d a m 0≠1

/-- Uniform coordinate and interior-cell bounds for finitely branching safe words. -/
theorem safe_bounds {a : Nat → Nat} {m : Nat} (h : Safe a m) :
    (∀ i t, 1≤t → i+t≤m → d a t i ≤ 2^i) ∧
    ∀ i, i≤m → 2 ≤ a i ∧ a i≤2^i+1 := by
  have cell (i t : Nat) (pos : 1≤t) (fit : i+t≤m) : d a t i ≤ 2^i := by
    induction i generalizing t with
    | zero => rw [h.edge _ pos (by omega)]; decide
    | succ i ih =>
      have left := ih t pos (by omega)
      have above := ih (t+1) (by omega) (by omega)
      change absDiff (d a t i) (d a t (i+1)) ≤ 2^i at above
      unfold absDiff at above
      rw [Nat.pow_succ]; omega
  refine ⟨cell,?_⟩
  intro i fit
  induction i with
  | zero => simp [h.root]
  | succ i ih =>
    have prev := ih (by omega)
    have step := cell i 1 (by omega) (by omega)
    change absDiff (a i) (a (i+1)) ≤ 2^i at step
    have := h.inc i (by omega)
    unfold absDiff at step
    rw [Nat.pow_succ]; omega

private theorem prime_dvd_primorial {i k : Nat} (h : i<k) : nthPrime i ∣ primorial k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases eq : i=k
    · subst i; exact Nat.dvd_mul_left .. 
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_right ..)

private theorem eligible_prime {k x : Nat} (lo : 2≤x) (size : x < nthPrime k * nthPrime k)
    (el : Eligible (primorial k) x) : IsPrime x := by
  rcases el with pr|unit
  · exact pr
  have large (z : Nat) (hz : 2≤z) (dv : z∣x) : nthPrime k ≤ z := by
    obtain ⟨p,pr,pz⟩ := prime_divisor_exists z hz
    obtain ⟨j,repr⟩ := nthPrime_surjective pr
    by_cases small : j<k
    · have both := Nat.dvd_gcd (Nat.dvd_trans pz dv) (repr ▸ prime_dvd_primorial small)
      rw [unit.gcd_eq_one] at both
      have := Nat.eq_one_of_dvd_one both
      have := pr.1; omega
    · have ord : nthPrime k ≤ p := by
        by_cases e : j=k
        · rw [←repr,e]; exact Nat.le_refl _
        · rw [←repr]; exact Nat.le_of_lt (nthPrime_strict (by omega))
      exact Nat.le_trans ord (Nat.le_of_dvd (by omega) pz)
  refine ⟨lo,?_⟩
  rintro u ⟨v,eq⟩
  by_cases eq1 : u=1
  · exact Or.inl eq1
  by_cases eq2 : v=1
  · simp [eq2] at eq; exact Or.inr eq.symm
  have positive : 0<u*v := by omega
  have := Nat.pos_of_mul_pos_left positive
  have := Nat.pos_of_mul_pos_right positive
  have ul := large u (by omega) ⟨v,eq⟩
  have vl := large v (by omega) ⟨u,eq.trans (Nat.mul_comm ..)⟩
  have := Nat.mul_le_mul ul vl
  omega

/-- Once the first omitted prime squared exceeds the largest possible safe
entry, the wheel and primality tests coincide on every cell of a safe input prefix. -/
theorem finite_wheel_exact {a : Nat → Nat} {k m : Nat} (h : Safe a m)
    (cutoff : 2^m+1 < nthPrime k * nthPrime k) :
    (∀ i, i≤m → Eligible (primorial k) (a i)) ↔ (∀ i, i≤m → IsPrime (a i)) := by
  refine ⟨fun ok i hi => ?_,fun primes i hi => Or.inl (primes i hi)⟩
  have bounds := (safe_bounds h).2 i hi
  have monotone := Nat.pow_le_pow_right (by decide : 0<2) hi
  exact eligible_prime bounds.1 (by omega) (ok i hi)

private theorem restrict {a : Nat → Nat} {k m : Nat} (h : Safe a m) (le : k≤m) : Safe a k :=
  ⟨h.root,fun i hi => h.inc i (by omega),fun s hs ht => h.edge s hs (by omega)⟩

/-- Arbitrarily deep diagonal primorial tests for safe words are equivalent
to one infinite safe word selected entirely from the increasing primes. -/
theorem wheel_prefixes_iff_prime_spine : WheelPrefixes ↔ PrimeSpine := by
  constructor
  · intro wheels
    let bounded (a : Nat → Nat) := ∀ i, a i ≤ 2^i+1
    let OK (k : Nat) (a : Nat → Nat) := bounded a ∧ Safe a k ∧ ∀ i, i≤k → IsPrime (a i)
    have stage (k : Nat) : ∃ a, OK k a := by
      let T := k+2^k+2
      obtain ⟨f,hf,el⟩ := wheels T
      have le : k≤T := Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)
      have h := restrict hf le
      have primes := (finite_wheel_exact (k:=T) h (by
        have big : 2^k+1<T := by dsimp [T]; omega
        have lower := nthPrime_lower T
        have square := Nat.mul_le_mul_left (nthPrime T) (show 1≤nthPrime T by omega)
        simp only [Nat.mul_one] at square
        omega)).mp (fun i hi => el i (by omega))
      let g i := if i≤k then f i else 0
      have eq (i : Nat) (hi : i≤k) : g i=f i := by simp [g,hi]
      refine ⟨g,fun i => ?_,⟨(eq 0 (by omega)).trans h.root,?_,?_⟩,?_⟩
      · by_cases hi : i≤k
        · rw [eq i hi]; exact ((safe_bounds h).2 i hi).2
        · simp [g,hi]
      · intro i hi; rw [eq i (by omega),eq (i+1) (by omega)]; exact h.inc i hi
      · intro t ht hk
        rw [triangle_congr (b:=f) t 0 (fun j _ hj => eq j (by omega))]
        exact h.edge t ht hk
      · intro i hi; rw [eq i hi]; exact primes i hi
    obtain ⟨a,limit⟩ := WindowCompact.diagonal_windows OK (fun i => 2^i+1)
      (fun _ _ _ le h => ⟨h.1,restrict h.2.1 le,fun i hi => h.2.2 i (by omega)⟩)
      (fun _ _ h => h.1) stage
    refine ⟨a,fun i => ?_,fun m => ?_⟩
    · obtain ⟨g,hg,eq⟩ := limit (i+1) i
      rw [←eq i (by omega)]; exact hg.2.2 i (by omega)
    · obtain ⟨g,hg,eq⟩ := limit (m+1) m
      refine ⟨(eq 0 (by omega)).symm.trans hg.2.1.root,?_,?_⟩
      · intro i hi; rw [←eq i (by omega),←eq (i+1) (by omega)]
        exact hg.2.1.inc i hi
      · intro t ht hk
        rw [triangle_congr (b:=g) t 0 (fun j _ hj => (eq j (by omega)).symm)]
        exact hg.2.1.edge t ht hk
  · rintro ⟨a,pr,safe⟩ k
    exact ⟨a,safe k,fun i _ => Or.inl (pr i)⟩

/-- Splice a first failure at exactly the next row and continue in the unit
class 1 modulo W. The ordinary cap is explicit and depends on the chosen depth. -/
theorem failure_after_safe_prefix {W n : Nat} {a : Nat → Nat}
    (hw : 0<W) (hn : 1≤n) (safe : Safe a n) (sieved : ∀ i, i≤n → Eligible W (a i)) :
    FailureAt W (2^(n+1)+1+W) (n+1) := by
  let B := 2^(n+1)
  let first := 1+W*(B/W+1)
  let b i := if i≤n then a i else 1+W*(B/W+1+(i-(n+1)))
  have bounds : B+1 < first ∧ first≤B+1+W := by
    have := Nat.div_add_mod B W
    have := Nat.mod_lt B hw
    dsimp [first]
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have eq (i : Nat) (hi : i≤n) : b i=a i := by simp [b,hi]
  have jump : b (n+1)=first := by simp [b,first,show ¬n+1≤n by omega]
  have upper (i : Nat) (hi : i≤n) : a i≤B+1 := by
    have := ((safe_bounds safe).2 i hi).2
    have := Nat.pow_le_pow_right (by decide : 0<2) (show i≤n+1 by omega)
    dsimp [B]; omega
  have one : a 1=3 := by
    have step := safe.edge 1 (by decide) hn
    have inc := safe.inc 0 (by omega)
    change absDiff (a 0) (a 1)=1 at step
    rw [safe.root, absDiff] at step
    change a 0 < a 1 at inc
    rw [safe.root] at inc
    omega
  have increasing (i : Nat) : b i < b (i+1) ∧ b (i+1)-b i ≤ B+1+W := by
    by_cases before : i<n
    · rw [eq i (by omega), eq (i+1) (by omega)]
      exact ⟨safe.inc i before,by have := upper (i+1) (by omega); omega⟩
    by_cases boundary : i=n
    · subst i; rw [eq n (by omega),jump]
      have := upper n (by omega)
      omega
    have h : b (i+1) = b i+W := by
      simp only [b,ite_eq_right (show ¬i≤n by omega),ite_eq_right (show ¬i+1≤n by omega)]
      rw [show i+1-(n+1)=i-(n+1)+1 by omega, ←Nat.add_assoc _ (i-(n+1)) 1,
        Nat.mul_add, Nat.mul_one]
      omega
    rw [h]; exact ⟨Nat.lt_add_of_pos_right hw,by simp only [Nat.add_sub_cancel_left]; exact Nat.le_add_left ..⟩
  have earlier (s : Nat) (lo : 1≤s) (hi : s<n+1) : d b s 0=1 := by
    rw [triangle_congr (b:=a) s 0 (fun j _ hj => eq j (by omega))]
    exact safe.edge s lo (by omega)
  refine ⟨b,(eq 0 (by omega)).trans safe.root,(eq 1 hn).trans one,?_,increasing,earlier,?_⟩
  · intro i
    by_cases hi : i≤n
    · rw [eq i hi]; exact sieved i hi
    · right
      simp [b,hi,Nat.Coprime]
  · intro passed
    have all : Safe b (n+1) :=
      ⟨(eq 0 (by omega)).trans safe.root,fun i _ => (increasing i).1,
       fun s lo hi => by
         rcases Nat.lt_or_eq_of_le hi with l|rfl
         · exact earlier s lo l
         · exact passed⟩
    have := ((safe_bounds all).2 (n+1) (by omega)).2
    rw [jump] at this
    exact Nat.not_lt_of_ge this bounds.1

private theorem primorial_pos (k : Nat) : 0 < primorial k := by
  induction k with
  | zero => decide
  | succ k ih => exact Nat.mul_pos ih (by have := (nthPrime_prime k).1; omega)

/-- With a cap that can depend on depth, the general wheel failure problem
is exactly equivalent to the existence of an infinite rooted safe prime subsequence. -/
theorem variable_caps_iff_prime_spine :
    (∀ W n, 0<W → 1≤n → FailureAt W (2^(n+1)+1+W) (n+1)) ↔ PrimeSpine := by
  constructor
  · intro family
    apply wheel_prefixes_iff_prime_spine.mp
    intro k
    obtain ⟨a,root,_,el,inc,safe,_⟩ := family (primorial k) (k+1) (primorial_pos k) (by omega)
    exact ⟨a,⟨root,fun i _ => (inc i).1,fun s lo hi => safe s lo (by omega)⟩,
      fun i _ => el i⟩
  · rintro ⟨a,pr,safe⟩ W n hw hn
    exact failure_after_safe_prefix hw hn (safe n) (fun i _ => Or.inl (pr i))

/-- Even allowing a different cap for every primorial, arbitrary delays
at each cap would give a prime-only safe path. No assumption on the rate of
growth of those caps enters the compactness argument. -/
theorem prime_spine_of_delayed_primorials
    (families : ∀ k, 3≤k → ∃ C, Delayed (primorial k) C) : PrimeSpine := by
  apply wheel_prefixes_iff_prime_spine.mp
  intro k
  obtain ⟨C,all⟩ := families (k+3) (by omega)
  have dvd : primorial k ∣ primorial (k+3) := by
    apply Nat.dvd_trans (Nat.dvd_mul_right .. : primorial k ∣ primorial (k+1))
    apply Nat.dvd_trans (Nat.dvd_mul_right .. : primorial (k+1) ∣ primorial (k+2))
    exact Nat.dvd_mul_right ..
  obtain ⟨a,s,after,root,_,el,inc,good,_⟩ :=
    delayed_projection dvd (Nat.le_refl C) all k
  exact ⟨a,⟨root,fun i _ => (inc i).1,fun t lo hi => good t lo (by omega)⟩,
    fun i _ => el i⟩

end Conjecture.WheelGeneral
