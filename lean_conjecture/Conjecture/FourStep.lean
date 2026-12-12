import Conjecture.Coupled
import Conjecture.PrimeAttainment
namespace Conjecture.FourStep
private theorem alternatives (a b : Nat) :
    a + absDiff a b = b ∨ b + absDiff a b = a := by
  unfold absDiff
  omega

private theorem five_values (a b c d e lo M : Nat)
    (ha : lo ≤ a ∧ a ≤ lo+M) (hb : lo ≤ b ∧ b ≤ lo+M)
    (hc : lo ≤ c ∧ c ≤ lo+M) (hd : lo ≤ d ∧ d ≤ lo+M)
    (he : lo ≤ e ∧ e ≤ lo+M) :
    let u := absDiff a b
    let v := absDiff b c
    let w := absDiff c d
    let z := absDiff d e
    let x := absDiff u v
    let y := absDiff v w
    let s := absDiff w z
    let p := absDiff x y
    let q := absDiff y s
    3*absDiff p q ≤ 2*M + absDiff a e := by
  intro u v w z x y s p q
  have hu : a+u=b ∨ b+u=a := alternatives a b
  have hv : b+v=c ∨ c+v=b := alternatives b c
  have hw : c+w=d ∨ d+w=c := alternatives c d
  have hz : d+z=e ∨ e+z=d := alternatives d e
  have hx : u+x=v ∨ v+x=u := alternatives u v
  have hy : v+y=w ∨ w+y=v := alternatives v w
  have hs : w+s=z ∨ z+s=w := alternatives w z
  have hp : x+p=y ∨ y+p=x := alternatives x y
  have hq : y+q=s ∨ s+q=y := alternatives y s
  have tip := alternatives p q
  have left : a ≤ e + absDiff a e := by unfold absDiff; omega
  have right : e ≤ a + absDiff a e := by unfold absDiff; omega
  clear_value u v w z x y s p q
  omega

/-- After four rows the tip uses at most two thirds of the oscillation plus
one third of the absolute difference of the two endpoints. -/
theorem fourth_difference_bound (a : Nat → Nat) (r i lo M : Nat)
    (box : ∀ j ≤ 4, lo ≤ d a r (i+j) ∧ d a r (i+j) ≤ lo+M) :
    3 * d a (r+4) i ≤ 2*M + absDiff (d a r i) (d a r (i+4)) := by
  exact five_values _ _ _ _ _ lo M (box 0 (by decide)) (box 1 (by decide))
    (box 2 (by decide)) (box 3 (by decide)) (box 4 (by decide))

private theorem endpoint_bound {u v x y : Nat}
    (hx : InParityBox u x) (hy : InParityBox v y) :
    absDiff x y ≤ differenceCap u v := by
  unfold InParityBox at hx hy
  unfold absDiff differenceCap
  omega

/-- Upper bound rounded to the unique output parity for five independent
input boxes. Only their maxima and low bits are used. -/
def fourthCap (u : Nat → Nat) (i : Nat) : Nat :=
  let a := u i
  let b := u (i+1)
  let c := u (i+2)
  let d := u (i+3)
  let e := u (i+4)
  let high := max a (max b (max c (max d e)))
  let low := min (a%2) (min (b%2) (min (c%2) (min (d%2) (e%2))))
  let bound := (2*(high-low) + differenceCap a e)/3
  bound - ((bound+(a%2+e%2)%2)%2)

/-- Any five actual entries in the indicated boxes satisfy the fourth-row
cap, including when their lower and upper endpoints coincide. -/
theorem fourth_cap_bounds (a u : Nat → Nat) (r i : Nat)
    (fits : ∀ j ≤ 4, InParityBox (u (i+j)) (d a r (i+j))) :
    InParityBox (fourthCap u i) (d a (r+4) i) := by
  let high := max (u i) (max (u (i+1)) (max (u (i+2)) (max (u (i+3)) (u (i+4)))))
  let low := min (u i%2) (min (u (i+1)%2) (min (u (i+2)%2) (min (u (i+3)%2) (u (i+4)%2))))
  have localBounds (j : Nat) (hj : j ≤ 4) :
      low ≤ d a r (i+j) ∧ d a r (i+j) ≤ high := by
    rcases fits j hj with ⟨hx,bit⟩
    have ij : low ≤ u (i+j)%2 ∧ u (i+j) ≤ high := by
      dsimp [low, high]
      have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
      rcases cases with h|h|h|h|h <;> subst j <;> (try simp only [Nat.add_zero]) <;> omega
    omega
  have e0 := fits 0 (by decide)
  have e4 := fits 4 (by decide)
  simp only [Nat.add_zero] at e0
  have estimate := fourth_difference_bound a r i low (high-low)
    (fun j hj => by have := localBounds j hj; omega)
  have ends := endpoint_bound e0 e4
  have bits := frobenius_jump a 2 r i
  change d a (r+4) i % 2 = (d a r i % 2 + d a r (i+4) % 2) % 2 at bits
  rw [e0.2,e4.2] at bits
  change InParityBox
    (((2*(high-low)+differenceCap (u i) (u (i+4)))/3) -
     (((2*(high-low)+differenceCap (u i) (u (i+4)))/3 +
         (u i%2+u (i+4)%2)%2)%2)) (d a (r+4) i)
  unfold InParityBox
  omega


/-- A single interior unit at a cap-three cut controls the top subtriangle
when the left boundary visits odd parity within the marker's reach. -/
theorem root_of_interior_unit (a : Nat → Nat) (r t w j : Nat)
    (cap : ∀ k, k ≤ t+w → d a r k ≤ 3)
    (marker : d a r j = 1) (left : w ≤ j) (right : j ≤ t)
    (odd : d a (r+t) 0 % 2 = 1) : d a (r+t+w) 0 ≤ 1 := by
  have top (i : Nat) (hi : i ≤ w) : d a (r+t) i ≤ 2 := by
    rw [d_restart]
    have cut := interior_marker (d a r) t i 3 (fun k _ hk => cap k (by omega))
      ⟨j, by omega, by omega, by omega, by omega⟩
    omega
  rw [d_restart]
  exact ternary_marker (d a (r+t)) w 0 (fun k _ hk => top k (by omega))
    ⟨0, Nat.le_refl _, by omega, by have := top 0 (Nat.zero_le _); omega⟩

private abbrev shortClean (B n : Nat) : Prop := ∀ f : Fin B, ¬(f.val+2 ∣ n)

private theorem shortClean_iff (B n : Nat) (lo : B+2 ≤ n)
    (hi : n < (B+2)*(B+2)) : shortClean B n ↔ IsPrime n := by
  constructor
  · intro hf
    refine ⟨by omega, ?_⟩
    rintro u ⟨v,prod⟩
    by_cases one : u=1
    · exact Or.inl one
    by_cases unit : v=1
    · exact Or.inr (by simpa [unit] using prod.symm)
    have pos : 0 < u*v := by omega
    have hu := Nat.pos_of_mul_pos_left pos
    have hv := Nat.pos_of_mul_pos_right pos
    have big (x : Nat) (hx : 2 ≤ x) (dvd : x ∣ n) : B+2 ≤ x := by
      apply Nat.le_of_not_gt
      intro small
      have bad := hf ⟨x-2,by omega⟩
      exact bad (by simpa [Nat.sub_add_cancel hx] using dvd)
    have bu := big u (by omega) ⟨v,prod⟩
    have bv := big v (by omega) ⟨u,prod.trans (Nat.mul_comm _ _)⟩
    have over := Nat.mul_le_mul bu bv
    omega
  · intro prime f dvd
    have := prime.2 (f.val+2) dvd
    have := f.isLt
    omega

/-- Trial divisors through a square-root cutoff suffice to identify a checked
short window in the canonical increasing prime enumeration. -/
private theorem short_window (pts : Nat → Nat) (L b width B : Nat)
    (start : 7 < pts 0) (bounds : B+2 ≤ b ∧ b+width < (B+2)*(B+2))
    (sites : ∀ j : Fin (L+2), b ≤ pts j.val ∧ pts j.val ≤ b+width ∧ shortClean B (pts j.val))
    (between : ∀ j : Fin (L+1), pts j.val < pts (j.val+1) ∧
      ∀ z : Fin (width+1), pts j.val < b+z.val → b+z.val < pts (j.val+1) →
      ¬shortClean B (b+z.val)) :
    ∃ i, ∀ j, j≤L+1 → nthPrime (i+1+j)=pts j := by
  apply PrimeAttainment.prime_window_index pts L start
  · intro j hj
    obtain ⟨lo, hi, good⟩ := sites ⟨j,by omega⟩
    change b ≤ pts j at lo
    change pts j ≤ b+width at hi
    exact (shortClean_iff B _ (by omega) (by omega)).mp good
  · exact fun j hj => (between ⟨j,by omega⟩).1
  · intro j hj z hl hu prime
    have lo := (sites ⟨j,by omega⟩).1
    have hi := (sites ⟨j+1,by omega⟩).2.1
    change b ≤ pts j at lo
    change pts (j+1) ≤ b+width at hi
    have eq : b+(z-b)=z := by omega
    have bad := (between ⟨j,by omega⟩).2 ⟨z-b,by omega⟩
    change pts j < b+(z-b) → b+(z-b) < pts (j+1) → _ at bad
    simp only [eq] at bad
    exact bad hl hu ((shortClean_iff B _ (by omega) (by omega)).mpr prime)

set_option maxRecDepth 4096 in
/-- Equality with distinct maximum and minimum already occurs on consecutive
primes. The five half-gaps have oscillation six and equal endpoints. -/
theorem canonical_fourth_equality :
    ∃ i, nthPrime (i+1) = 15187 ∧
      (∀ j : Fin 5, h1 (i+j.val) = ([3,3,9,5,3] : List Nat)[j.val]!) ∧
      h 4 i = 4 := by
  let pts (j : Nat) := ([15187,15193,15199,15217,15227,15233] : List Nat)[j]!
  obtain ⟨i, word⟩ := short_window pts 4 15187 46 124
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have gaps (j : Fin 5) : h1 (i+j.val) = ([3,3,9,5,3] : List Nat)[j.val]! := by
    unfold h1
    rw [show i+j.val+1=i+1+j.val by omega,show i+j.val+2=i+1+(j.val+1) by omega,
        word j.val (by omega), word (j.val+1) (by omega)]
    exact (by decide +kernel : ∀ k : Fin 5, (pts (k.val+1)-pts k.val)/2 =
      ([3,3,9,5,3] : List Nat)[k.val]!) j
  refine ⟨i,word 0 (by decide),gaps,?_⟩
  change d h1 4 i = 4
  have vals := And.intro (gaps 0) (And.intro (gaps 1) (And.intro (gaps 2)
    (And.intro (gaps 3) (gaps 4))))
  change h1 i = 3 ∧ h1 (i+1) = 3 ∧ h1 (i+2) = 9 ∧ h1 (i+3) = 5 ∧ h1 (i+4) = 3 at vals
  obtain ⟨a,b,c,f,e⟩ := vals
  simp only [d, a,b,c,f,e]
  decide

set_option maxRecDepth 8192 in
/-- Two unequal settled windows with overlap one below the sufficient
height can have a bad union apex on genuine consecutive primes. At depth
nine its sole surviving larger-parent descendant has value two between
neighbors nine and eight, so this ancestry ends at depth ten. -/
theorem canonical_short_overlap :
    ∃ i, (∀ u : Fin 14, nthPrime (i+1+u.val) =
      ([81973,82003,82007,82009,82013,82021,82031,82037,82039,82051,82067,82073,
        82129,82139] : List Nat)[u.val]!) ∧
      let j := i+2
      (∀ u : Fin 4, h 2 (j+u.val) = ([1,1,1,0] : List Nat)[u.val]!) ∧
      (∀ u : Fin 2, h 3 (j+4+u.val) = 0) ∧
      (∀ s < 8, h s j ≤ 1) ∧ h 8 j = 2 ∧
      (∀ u : Fin 5, h 8 (i+u.val) = ([9,0,2,10,1] : List Nat)[u.val]!) ∧
      (∀ u : Fin 4, h 9 (i+u.val) = ([9,2,8,9] : List Nat)[u.val]!) := by
  let pts (u : Nat) := ([81973,82003,82007,82009,82013,82021,82031,82037,82039,
      82051,82067,82073,82129,82139] : List Nat)[u]!
  obtain ⟨i,word⟩ := short_window pts 12 81973 166 286
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  let vals (u : Nat) := ([15,2,1,2,4,5,3,1,6,8,3,28,5] : List Nat)[u]!
  have gaps (u : Nat) (hu : u<13) : h1 (i+u)=vals u := by
    unfold h1
    rw [show i+u+1=i+1+u by omega, show i+u+2=i+1+(u+1) by omega,
      word u (by omega), word (u+1) (by omega)]
    exact (by decide +kernel : ∀ k : Fin 13, (pts (k.val+1)-pts k.val)/2=vals k.val)
      ⟨u,hu⟩
  have row (r u : Nat) (hu : u+r<13) : h r (i+u)=d vals r u := by
    induction r generalizing u with
    | zero => exact gaps u (by omega)
    | succ r ih =>
      change absDiff (h r (i+u)) (h r (i+u+1)) =
        absDiff (d vals r u) (d vals r (u+1))
      rw [ih u (by omega), show i+u+1=i+(u+1) by omega, ih (u+1) (by omega)]
  refine ⟨i,fun u => word u.val (by have := u.isLt; omega), ?_⟩
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    rw [Nat.add_assoc, row 2 (2+u.val) (by have := u.isLt; omega)]
    exact (by decide +kernel : ∀ k : Fin 4,
      d vals 2 (2+k.val)=([1,1,1,0] : List Nat)[k.val]!) u
  · intro u
    rw [show i+2+4+u.val=i+(6+u.val) by omega, row 3 (6+u.val) (by have := u.isLt; omega)]
    exact (by decide +kernel : ∀ k : Fin 2, d vals 3 (6+k.val)=0) u
  · intro s hs
    rw [row s 2 (by omega)]
    exact (by decide +kernel : ∀ k : Fin 8, d vals k.val 2 ≤ 1) ⟨s,hs⟩
  · rw [row 8 2 (by decide)]
    decide +kernel
  · intro u
    rw [row 8 u.val (by have := u.isLt; omega)]
    exact (by decide +kernel : ∀ k : Fin 5,
      d vals 8 k.val=([9,0,2,10,1] : List Nat)[k.val]!) u
  · intro u
    rw [row 9 u.val (by have := u.isLt; omega)]
    exact (by decide +kernel : ∀ k : Fin 4,
      d vals 9 k.val=([9,2,8,9] : List Nat)[k.val]!) u

end Conjecture.FourStep
