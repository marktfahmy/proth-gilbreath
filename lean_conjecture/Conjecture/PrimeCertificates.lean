import Conjecture.Defs

namespace Conjecture.PrimeCertificates

/-- Binary modular powering with enough structural fuel for a 64-bit exponent. -/
def powRem (n a : Nat) : Nat → Nat → Nat
  | 0, _ => 1%n
  | k+1, e =>
    let u := powRem n a k (e/2)
    ((u*u)%n * (if e%2=0 then 1 else a))%n

private theorem powRem_spec (n a k e : Nat) (he : e<2^k) : powRem n a k e = a^e%n := by
  induction k generalizing e with
  | zero => rw [show e=0 by simpa using he]; rfl
  | succ k ih =>
    rw [Nat.pow_succ] at he
    simp only [powRem, ih (e/2) (by omega), Nat.mod_mul_mod, Nat.mul_mod_mod]
    by_cases even : e%2=0
    · simp only [even,ite_true,Nat.mul_one]
      rw [←Nat.pow_add,show e/2+e/2=e by omega]
    · simp only [even,ite_false,←Nat.pow_add,←Nat.pow_succ]
      rw [show (e/2+e/2).succ=e by omega]

private theorem prime_factor_mem {q : Nat} (hp : IsPrime q) (fs : List Nat)
    (primes : ∀ p∈fs, IsPrime p) (dv : q∣fs.prod) : q∈fs := by
  induction fs with
  | nil => have := Nat.dvd_one.mp dv; have := hp.1; omega
  | cons p ps ih =>
    by_cases same : q=p
    · simp [same]
    · have co : Nat.Coprime q p := by
        rcases hp.2 (Nat.gcd q p) (Nat.gcd_dvd_left ..) with one|eq
        · exact one
        · have pp := primes p (by simp)
          have dd := Nat.gcd_dvd_right q p
          rw [eq] at dd
          rcases pp.2 q dd with one|eq
          · have := hp.1; omega
          · contradiction
      exact List.mem_cons_of_mem _ (ih (fun u hu => primes u (by simp [hu]))
        (co.dvd_of_dvd_mul_left dv))

/-- Lucas' full-order criterion, using the project's canonical primality predicate. -/
theorem lucas_prime {n a : Nat} (hn : 2≤n) (fs : List Nat)
    (primes : ∀ q∈fs, IsPrime q) (prod : fs.prod=n-1)
    (unit : a^(n-1)%n=1) (tests : ∀ q∈fs, a^((n-1)/q)%n ≠ 1) : IsPrime n := by
  let N := n-1
  have Npos : 0<N := by dsimp [N]; omega
  have oneN : 1%n=1 := Nat.mod_eq_of_lt (by omega)
  obtain ⟨t,⟨tpos,atOne⟩,least⟩ := least_nat_witness
    (P := fun t => 0<t ∧ a^t%n=1) ⟨N,Npos,unit⟩
  have multiples (v : Nat) : a^(t*v)%n=1 := by
    induction v with
    | zero => simpa using oneN
    | succ v ih => rw [Nat.mul_succ,Nat.pow_add,Nat.mul_mod,ih,atOne]; simpa using oneN
  have divides : t ∣ N := by
    apply Nat.dvd_of_mod_eq_zero
    have rep := Nat.mod_add_div N t
    have returnToOne : a^(N%t)%n=1 := by
      have e : a^(N%t+t*(N/t))%n=1 := by rw [rep]; exact unit
      rw [Nat.pow_add,Nat.mul_mod,multiples,Nat.mul_one,Nat.mod_mod] at e
      exact e
    by_cases eq : N%t=0
    · exact eq
    · have := least (N%t) ⟨by omega,returnToOne⟩
      have := Nat.mod_lt N tpos
      omega
  obtain ⟨v,hv⟩ := divides
  have full : t=N := by
    by_cases big : 2≤v
    · obtain ⟨q,hq,w,hw⟩ := prime_divisor_exists v big
      have equation : N=q*(t*w) := by rw [hv,hw]; ac_rfl
      have mem := prime_factor_mem hq fs primes
        (show q∣fs.prod by rw [prod]; exact ⟨_,equation⟩)
      have divided : N/q=t*w := by rw [equation,Nat.mul_div_cancel_left _ (by have := hq.1; omega)]
      exact False.elim (tests q mem (by change a^(N/q)%n=1; rw [divided]; exact multiples w))
    · have v1 : v=1 := by by_cases e : v=0; simp [e] at hv; omega; omega
      simpa [v1] using hv.symm
  let xs := (List.range N).map (fun i => a^i%n)
  have distinct : xs.Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j _ hj hij
    simp only [xs,List.length_map,List.length_range] at hj
    simp only [xs,List.getElem_map,List.getElem_range]
    intro equal
    have e := congrArg (fun x => (x*a^(N-i))%n) equal
    simp only [Nat.mod_mul_mod,←Nat.pow_add] at e
    have add : i+(N-i)=N := by omega
    have add' : j+(N-i)=N+(j-i) := by omega
    rw [add,add',Nat.pow_add,Nat.mul_mod,unit,Nat.one_mul,Nat.mod_mod] at e
    have low := least (j-i) ⟨by omega,e.symm⟩
    omega
  refine ⟨hn,?_⟩
  intro d hd
  by_cases one : d=1
  · exact Or.inl one
  · right
    apply Classical.byContradiction
    intro neq
    have dpos := Nat.pos_of_dvd_of_pos hd (by omega)
    have dlt : d<n := by have := Nat.le_of_dvd (by omega) hd; omega
    have sub : xs ⊆ ((List.range n).erase 0).erase d := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      have hiN := List.mem_range.mp hi
      have nondiv : ¬d∣a^i%n := by
        intro bad
        have raw := (Nat.dvd_mod_iff hd).mp bad
        have big := Nat.dvd_mul_right_of_dvd raw (a^(N-i))
        rw [←Nat.pow_add,show i+(N-i)=N by omega] at big
        have last := (Nat.dvd_mod_iff hd).mpr big
        rw [unit] at last
        exact one (Nat.dvd_one.mp last)
      refine ((List.nodup_range.erase 0).mem_erase_iff).mpr ⟨?_,List.nodup_range.mem_erase_iff.mpr ⟨?_,List.mem_range.mpr (Nat.mod_lt _ (by omega))⟩⟩
      · intro e; exact nondiv (e ▸ Nat.dvd_refl d)
      · intro e; exact nondiv (e ▸ Nat.dvd_zero d)
    have impossible := distinct.length_le_of_subset sub
    have mem0 : 0∈List.range n := List.mem_range.mpr (by omega)
    have memd : d∈(List.range n).erase 0 :=
      List.nodup_range.mem_erase_iff.mpr ⟨by omega,List.mem_range.mpr dlt⟩
    simp only [xs,List.length_map,List.length_range,List.length_erase_of_mem memd,
      List.length_erase_of_mem mem0] at impossible
    dsimp [N] at impossible
    omega

structure Record where
  n : Nat
  base : Nat
  factors : List Nat
deriving Inhabited

def Record.check (p : Record) (known : List Nat) : Bool :=
  decide (2≤p.n ∧ p.n<2^64 ∧ p.factors.prod=p.n-1 ∧
    powRem p.n p.base 64 (p.n-1)=1) &&
  p.factors.all (fun q => decide (q∈known ∧ powRem p.n p.base 64 ((p.n-1)/q)≠1))

def checkTable : List Record → List Nat → Bool
  | [], _ => true
  | p::ps, known => p.check known && checkTable ps (p.n::known)

/-- A checked table supplies primality for every recorded integer. -/
theorem table_primes (ps : List Record) (known : List Nat) (base : ∀ q∈known, IsPrime q)
    (ok : checkTable ps known = true) : ∀ p∈ps, IsPrime p.n := by
  induction ps generalizing known with
  | nil => simp
  | cons p ps ih =>
    simp only [checkTable,Bool.and_eq_true,Record.check,decide_eq_true_eq,List.all_eq_true] at ok
    obtain ⟨⟨⟨hn,width,prod,one⟩,factor⟩,rest⟩ := ok
    have valid := lucas_prime hn p.factors (fun q hq => base q (factor q hq).1) prod
      (by rwa [powRem_spec _ _ _ _ (by omega)] at one)
      (by intro q hq; have hh := (factor q hq).2
          rwa [powRem_spec _ _ _ _ (by have := Nat.div_le_self (p.n-1) q; omega)] at hh)
    intro t ht
    rcases List.mem_cons.mp ht with eq|inside
    · exact eq ▸ valid
    · exact ih (p.n::known) (fun q hq => (List.mem_cons.mp hq).elim (fun eq => eq ▸ valid)
        (base q)) rest t inside

end Conjecture.PrimeCertificates
