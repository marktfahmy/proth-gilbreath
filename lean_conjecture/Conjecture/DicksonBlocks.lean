import Conjecture.PrimeAttainment
import Conjecture.SharpConstellations

namespace Conjecture.DicksonBlocks

open PrimeAttainment SharpConstellations ShallowWheel

/-- The qualitative linear prime-tuples conjecture, with positive slopes and
nonnegative constant terms. Each pair (a,b) represents the form an+b. -/
def LinearPrimeTuples : Prop :=
  ∀ forms : List (Nat × Nat), (∀ f∈forms, 0<f.1) →
    (∀ q, IsPrime q → ∃ n, ∀ f∈forms, ¬q∣(f.1*n+f.2)) →
    ∀ lower, ∃ n, lower<n ∧ ∀ f∈forms, IsPrime (f.1*n+f.2)

/-- Under Dickson's hypothesis, the specified shapes themselves occur
arbitrarily late as blocks of consecutive canonical primes. -/
theorem dickson_extremal_blocks (H : LinearPrimeTuples) (D N : Nat) :
    ∃ i, N<i ∧ PrimeWindow D (cutoff D) i ∧
      ∀ j, j≤cutoff D+1 → nthPrime (i+1+j)=nthPrime (i+1)+(offsets D)[j]! := by
  obtain ⟨_,b,M,start,pos,_,window,composite,admissible⟩ :=
    extremal_constellations D 210 (nthPrime (N+1)+7) (by decide)
  let forms := (offsets D).map (fun s => (M,b+s))
  have formId (n s : Nat) : M*n+(b+s)=b+n*M+s := by rw [Nat.mul_comm M n]; omega
  obtain ⟨n,_,prime⟩ := H forms (by
    intro f hf
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hf
    exact pos) (by
      intro q hq
      obtain ⟨t,ht⟩ := admissible q hq
      refine ⟨t,fun f hf => ?_⟩
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hf
      simpa only [formId] using ht s hs) 0
  let x := b+n*M
  let p (j : Nat) := x+(offsets D)[j]!
  let g (j : Nat) := (witnessGaps D)[j]!
  let c := if D=2 then 2 else if D=4 then 4 else 0
  have cls : c=0 ∨ c=2 ∨ c=4 := by
    by_cases d : D=2 <;> by_cases e : D=4 <;> simp [c,d,e]
  have same : offsets D=offsets c ∧ cutoff D=cutoff c := by
    by_cases d : D=2 <;> by_cases e : D=4 <;> simp [c,d,e,offsets,cutoff]
  have check (v : Nat) (hv : v=0 ∨ v=2 ∨ v=4) :
      (offsets v)[0]! = 0 ∧
      (∀ j : Fin (cutoff v+2), (offsets v)[j.val]! ∈ offsets v ∧
          (offsets v)[j.val]! ≤ (offsets v)[cutoff v+1]!) ∧
      ∀ j : Fin (cutoff v+1), ∀ e∈offsets v,
        ¬((offsets v)[j.val]!<e ∧ e<(offsets v)[j.val+1]!) := by
    rcases hv with rfl|rfl|rfl <;> decide
  have data := check c cls
  rw [←same.1,←same.2] at data
  obtain ⟨zero,member,gutter⟩ := data
  have anchor : p 0=x := by change x+(offsets D)[0]! = x; rw [zero,Nat.add_zero]
  have pp (j : Nat) (hj : j≤cutoff D+1) : IsPrime (p j) := by
    have sel : (M,b+(offsets D)[j]!)∈forms := List.mem_map.mpr
      ⟨_,(member ⟨j,by omega⟩).1,rfl⟩
    simpa only [formId,p,x] using prime _ sel
  obtain ⟨_,steps,edges⟩ := window n
  change ∀ j, j≤cutoff D → 1≤g j ∧ g j≤5 ∧ p (j+1) = p j+2*g j at steps
  obtain ⟨i,atSite⟩ := prime_window_index p (cutoff D)
    (by rw [anchor]; dsimp [x]; omega) pp
    (by intro j hj; have := steps j hj; omega) (by
      intro j hj z lo hi
      let e := z-x
      have low : (offsets D)[j]!<e := by dsimp [p] at lo; dsimp [e]; omega
      have high : e<(offsets D)[j+1]! := by dsimp [p] at lo hi; dsimp [e]; omega
      have miss : e∉offsets D := fun he => gutter ⟨j,by omega⟩ e he ⟨low,high⟩
      have last : (offsets D)[j+1]! ≤ (offsets D)[cutoff D+1]! := (member ⟨j+1,by omega⟩).2
      have blocked := composite n e (by omega) miss
      have eq : b+n*M+e=z := by dsimp [p,x] at lo; dsimp [e,x]; omega
      simpa only [eq] using blocked)
  have base : nthPrime (i+1)=x := (atSite 0 (by omega)).trans anchor
  have later : N<i := by
    apply Nat.lt_of_not_ge
    intro early
    have ub : nthPrime (i+1)≤nthPrime (N+1) := by
      rcases Nat.lt_or_eq_of_le early with lt|rfl
      · exact Nat.le_of_lt (nthPrime_strict (by omega))
      · exact Nat.le_refl _
    rw [base] at ub; dsimp [x] at ub; omega
  have half (j : Nat) (hj : j≤cutoff D) : h1 (i+j)=g j := by
    unfold h1
    rw [show i+j+2=i+1+(j+1) by omega,show i+j+1=i+1+j by omega,atSite _ (by omega),
      atSite j (by omega),(steps j hj).2.2]
    omega
  refine ⟨i,later,⟨by rw [base]; dsimp [x]; omega,?_,?_⟩,?_⟩
  · intro j hj
    rw [show i+j+2=i+1+(j+1) by omega,show i+j+1=i+1+j by omega,atSite _ (by omega),
      atSite j (by omega),(steps j hj).2.2]
    have := (steps j hj).2.1; omega
  · intro j hj
    change absDiff (h1 (i+j)) (h1 (i+j+1))=0 ∨ absDiff (h1 (i+j)) (h1 (i+j+1))=D
    rw [half j (by omega),show i+j+1=i+(j+1) by omega,half (j+1) (by omega)]
    exact edges j hj
  · intro j hj
    rw [atSite j hj,base]

/-- The conditional exact cutoff includes the two-cell gap between current
unconditional lower and upper bounds for amplitude two. -/
theorem dickson_exact_prime_lengths (H : LinearPrimeTuples) (D L : Nat) (hD : D≠1) :
    (∀ N, ∃ i, N<i ∧ PrimeWindow D L i) ↔ L≤cutoff D := by
  constructor
  · intro arbitrarilyLate
    obtain ⟨i,_,start,cap,block⟩ := arbitrarilyLate 0
    exact prime_shallow_block_bound D L i hD start cap block
  · intro hl N
    obtain ⟨i,late,startcap,_⟩ := dickson_extremal_blocks H D N
    exact ⟨i,late,startcap.1,fun j hj => startcap.2.1 j (by omega),
      fun j hj => startcap.2.2 j (by omega)⟩

end Conjecture.DicksonBlocks
