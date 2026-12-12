import Conjecture.Erosion

namespace Conjecture.PascalPeak

/-- Binary difference with a zero-padded left edge. Translating a finite
word on the integer line to nonnegative indices makes this the ordinary
adjacent XOR difference, up to a shift of each successive row. -/
def rightDiff (a : Nat → Nat) : Nat → Nat
  | 0 => a 0%2
  | i+1 => (a (i+1)+a i)%2

def rightIter (a : Nat → Nat) : Nat → Nat → Nat
  | 0 => a
  | r+1 => rightDiff (rightIter a r)

private theorem restart (a : Nat → Nat) (r s : Nat) :
    rightIter a (r+s) = rightIter (rightIter a r) s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    change rightDiff (rightIter a (r+s)) = rightDiff (rightIter (rightIter a r) s)
    rw [ih]

private def integral (a : Nat → Nat) : Nat → Nat
  | 0 => a 0%2
  | i+1 => (integral a i+a (i+1))%2

private theorem prefix_bit (a : Nat → Nat) (i : Nat) : integral a i≤1 := by
  cases i <;> simp only [integral] <;> omega

private theorem diff_prefix (a : Nat → Nat) (i : Nat) :
    rightDiff (integral a) i=a i%2 := by
  cases i with
  | zero => simp [rightDiff,integral]
  | succ i =>
    simp only [rightDiff,integral]
    omega

private theorem prefix_diff_eq (a : Nat → Nat) (bits : ∀ i, a i≤1) :
    rightDiff (integral a)=a := by
  funext i
  have b := bits i
  rw [diff_prefix]
  omega

private theorem prefix_constant (a : Nat → Nat) (M : Nat)
    (tail : ∀ i, M+1≤i → a i=0) :
    ∀ i, M≤i → integral a i=integral a M := by
  have steps (k : Nat) : integral a (M+k)=integral a M := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show M+(k+1)=M+k+1 by omega,integral,tail _ (by omega),ih,Nat.add_zero]
      have b := prefix_bit a M
      omega
  intro i hi
  simpa only [Nat.add_sub_cancel' hi] using steps (i-M)

/-- Repeated prefix integration of a finite word terminates at a finite
word whose prefix parity is one on its entire far tail. -/
private theorem primitive (a : Nat → Nat) (M : Nat)
    (bits : ∀ i, a i≤1) (tail : ∀ i, M≤i → a i=0)
    (nonzero : ∃ i, a i=1) :
    ∃ ν b, (∀ i, b i≤1) ∧ (∃ K, ∀ i, K≤i → integral b i=1) ∧
      rightIter b ν=a := by
  induction M generalizing a with
  | zero =>
    obtain ⟨j,hj⟩ := nonzero
    have := tail j (Nat.zero_le _)
    omega
  | succ M ih =>
    have stable := prefix_constant a M tail
    by_cases one : integral a M=1
    · exact ⟨0,a,bits,⟨M,fun i hi => (stable i hi).trans one⟩,rfl⟩
    · have zero : integral a M=0 := by have := prefix_bit a M; omega
      have nz : ∃ i, integral a i=1 := by
        obtain ⟨j,hj⟩ := nonzero
        have e := diff_prefix a j
        rw [hj] at e
        cases j with
        | zero =>
          refine ⟨0,?_⟩
          change integral a 0%2=1%2 at e
          have := prefix_bit a 0
          omega
        | succ j =>
          change (integral a (j+1)+integral a j)%2=1%2 at e
          have b := prefix_bit a j
          have b' := prefix_bit a (j+1)
          by_cases h : integral a j=1
          · exact ⟨j,h⟩
          · exact ⟨j+1,by omega⟩
      obtain ⟨ν,b,bb,odd,eq⟩ := ih (integral a) (prefix_bit a)
        (fun i hi => (stable i hi).trans zero) nz
      refine ⟨ν+1,b,bb,odd,?_⟩
      change rightDiff (rightIter b ν)=a
      rw [eq,prefix_diff_eq a bits]

/-- Dyadic Frobenius on the zero-padded right difference. -/
private theorem frobenius (a : Nat → Nat) (w i : Nat) :
    rightIter a (2^w) i=(a i+if 2^w≤i then a (i-2^w) else 0)%2 := by
  induction w generalizing a i with
  | zero =>
    cases i <;> simp [rightIter,rightDiff]
  | succ w ih =>
    let D := 2^w
    have pos : 0<D := Nat.pow_pos (by decide)
    have power : 2^(w+1)=D+D := by rw [Nat.pow_succ]; dsimp [D]; omega
    rw [power,restart]
    have outer := ih (rightIter a D) i
    change rightIter (rightIter a D) D i=
      (rightIter a D i+if D≤i then rightIter a D (i-D) else 0)%2 at outer
    rw [outer]
    have inner := ih a i
    change rightIter a D i=(a i+if D≤i then a (i-D) else 0)%2 at inner
    rw [inner]
    by_cases h : D≤i
    · rw [ite_eq_left h,ite_eq_left h]
      have inner' := ih a (i-D)
      change rightIter a D (i-D)=(a (i-D)+if D≤i-D then a (i-D-D) else 0)%2 at inner'
      rw [inner']
      by_cases h' : D≤i-D
      · rw [ite_eq_left h',ite_eq_left (by omega : D+D≤i),
          show i-D-D=i-(D+D) by omega]
        omega
      · rw [ite_eq_right h',ite_eq_right (by omega : ¬D+D≤i)]
        omega
    · rw [ite_eq_right h,ite_eq_right h,ite_eq_right (by omega : ¬D+D≤i)]
      omega

private theorem primitive_peak (a : Nat → Nat) (w : Nat)
    (bits : ∀ i, a i≤1) (late : ∃ K,∀ i,K≤i → integral a i=1) :
    ∀ c<2^w, ∃ i, i%2^w=c ∧ rightIter a (2^w-1) i%2=1 := by
  let D := 2^w
  have pos : 0<D := Nat.pow_pos (by decide)
  have eq : rightIter a (D-1)=rightIter (integral a) D := by
    -- The right side's first fold is inverse to prefix integration.
    have init : rightIter (integral a) 1=a := prefix_diff_eq a bits
    calc
      rightIter a (D-1) = rightIter (rightIter (integral a) 1) (D-1) := by rw [init]
      _ = rightIter (integral a) (1+(D-1)) := (restart _ _ _).symm
      _ = rightIter (integral a) D := by rw [show 1+(D-1)=D by omega]
  have value (i : Nat) : rightIter a (D-1) i=
      (integral a i+if D≤i then integral a (i-D) else 0)%2 := by
    rw [eq]
    exact frobenius (integral a) w i
  obtain ⟨K,one⟩ := late
  intro c hc
  change c<D at hc
  apply Classical.byContradiction
  intro absent
  change ¬ (∃ i, i%D=c ∧ rightIter a (D-1) i%2=1) at absent
  have zero (k : Nat) : rightIter a (D-1) (c+D*k)%2=0 := by
    by_cases zero : rightIter a (D-1) (c+D*k)%2=0
    · exact zero
    · have phase : (c+D*k)%D=c := by
        rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc]
      exact False.elim (absent ⟨c+D*k,phase,by omega⟩)
  have vanish (k : Nat) : integral a (c+D*k)=0 := by
    induction k with
    | zero =>
      simp only [Nat.mul_zero,Nat.add_zero]
      have e := zero 0
      simp only [Nat.mul_zero,Nat.add_zero,value] at e
      rw [ite_eq_right (by omega : ¬D≤c),Nat.add_zero] at e
      have b := prefix_bit a c
      omega
    | succ k ih =>
      have e := zero (k+1)
      rw [value,Nat.mul_succ] at e
      rw [ite_eq_left (by omega : D≤c+(D*k+D)),
          show c+(D*k+D)-D=c+D*k by omega,ih,Nat.add_zero] at e
      have b := prefix_bit a (c+D*(k+1))
      rw [Nat.mul_succ] at b ⊢
      omega
  have enough : K≤c+D*K := by
    have mul := Nat.mul_le_mul_right K (show 1≤D by omega)
    rw [Nat.one_mul] at mul
    omega
  have last := one (c+D*K) enough
  rw [vanish K] at last
  omega

/-- A stride-D difference cannot remove the last occurrence of a
nonzero residue class: its least occupied index remains nonzero. -/
private theorem preserve (a : Nat → Nat) (w c : Nat)
    (hit : ∃ i, i%2^w=c ∧ a i%2=1) :
    ∃ i, i%2^w=c ∧ rightIter a (2^w) i%2=1 := by
  let D := 2^w
  have pos : 0<D := Nat.pow_pos (by decide)
  obtain ⟨i,⟨phase,odd⟩,least⟩ :=
    least_nat_witness (P := fun i => i%D=c ∧ a i%2=1) hit
  refine ⟨i,phase,?_⟩
  rw [frobenius]
  change (a i+if D≤i then a (i-D) else 0)%2%2=1
  by_cases h : D≤i
  · rw [ite_eq_left h]
    have prev : (i-D)%D=c := by
      rw [← Nat.add_mod_right (i-D) D,Nat.sub_add_cancel h,phase]
    have z : a (i-D)%2=0 := by
      by_cases eq : a (i-D)%2=0
      · exact eq
      · have bound := least (i-D) ⟨prev,by omega⟩
        omega
    omega
  · rw [ite_eq_right h]
    omega

/-- Finite Pascal peak. For every nonzero finitely supported binary word
on the zero-padded natural line, some row before the dyadic stride D
has an odd entry in every residue class modulo D. This is the integer
line criterion after translating the support into nonnegative indices. -/
theorem pascal_peak (a : Nat → Nat) (w M : Nat)
    (bits : ∀ i, a i≤1) (tail : ∀ i, M≤i → a i=0)
    (nonzero : ∃ i, a i=1) :
    ∃ r, r<2^w ∧ ∀ c<2^w, ∃ i, i%2^w=c ∧ rightIter a r i%2=1 := by
  let D := 2^w
  have pos : 0<D := Nat.pow_pos (by decide)
  obtain ⟨ν,b,bb,late,eq⟩ := primitive a M bits tail nonzero
  let r := D-1-ν%D
  have remainder := Nat.mod_lt ν pos
  have division := Nat.mod_add_div ν D
  have sum : ν+r=D-1+D*(ν/D) := by dsimp [r]; omega
  have each (k : Nat) : ∀ c<D, ∃ i, i%D=c ∧
      rightIter (rightIter b (D-1)) (D*k) i%2=1 := by
    induction k with
    | zero =>
      simpa only [Nat.mul_zero,rightIter] using primitive_peak b w bb late
    | succ k ih =>
      intro c hc
      rw [Nat.mul_succ,restart]
      exact preserve _ w c (ih c hc)
  refine ⟨r,by dsimp [r]; omega,?_⟩
  intro c hc
  rw [← eq,← restart,sum,restart]
  exact each (ν/D) c hc

/-- In the zero-padded right-difference convention a word supported in the
first M sites has its r-th row supported in the first M+r sites. -/
theorem rightIter_support (a : Nat → Nat) (M r i : Nat)
    (tail : ∀ j, M≤j → a j=0) (outside : M+r≤i) :
    rightIter a r i=0 := by
  induction r generalizing i with
  | zero => exact tail i (by omega)
  | succ r ih =>
    cases i with
    | zero => omega
    | succ i =>
      change (rightIter a r (i+1)+rightIter a r i)%2=0
      rw [ih (i+1) (by omega), ih i (by omega)]

private theorem even_cone (a : Nat → Nat) (r i : Nat)
    (all : ∀ j, j≤r → a (i+j)%2=0) : d a r i%2=0 := by
  induction r generalizing i with
  | zero => simpa [d] using all 0 (by decide)
  | succ r ih =>
    rw [d,absDiff_bit,ih i (fun j hj => all j (by omega)),
      ih (i+1) (fun j hj => by
        simpa [Nat.add_assoc,Nat.add_comm 1 j] using all (j+1) (by omega))]

private def padded (a : Nat → Nat) (b i : Nat) : Nat :=
  if b≤i then a (i-b) else 0

/-- Translate the zero-padded right difference into the actual forward
absolute-difference triangle, at the level of parity. -/
private theorem rightIter_padded (a : Nat → Nat) (b r j : Nat) (hr : r≤b) :
    rightIter a r j%2=d (padded a b) r (b+j-r)%2 := by
  induction r generalizing j with
  | zero =>
    simp only [rightIter,d,Nat.sub_zero,padded,ite_eq_left (Nat.le_add_right b j)]
    rw [show b+j-b=j by omega]
  | succ r ih =>
    cases j with
    | zero =>
      have shift : b+0-(r+1)=b-(r+1) := by omega
      rw [shift,d,absDiff_bit]
      have ev : d (padded a b) r (b-(r+1))%2=0 := by
        apply even_cone
        intro t ht
        unfold padded
        rw [ite_eq_right (by omega : ¬ b≤b-(r+1)+t)]
      rw [ev,show b-(r+1)+1=b+0-r by omega,← ih 0 (by omega)]
      change (rightIter a r 0%2)%2=(0+rightIter a r 0%2)%2
      omega
    | succ j =>
      change ((rightIter a r (j+1)+rightIter a r j)%2)%2 =
        absDiff (d (padded a b) r (b+(j+1)-(r+1)))
          (d (padded a b) r (b+(j+1)-(r+1)+1))%2
      rw [absDiff_bit,show b+(j+1)-(r+1)=b+j-r by omega,
        show b+j-r+1=b+(j+1)-r by omega,← ih j (by omega),← ih (j+1) (by omega)]
      omega

private theorem parity_congr (a b : Nat → Nat) (r i : Nat)
    (same : ∀ j, j≤r → a (i+j)%2=b (i+j)%2) :
    d a r i%2=d b r i%2 := by
  induction r generalizing i with
  | zero => simpa [d] using same 0 (by decide)
  | succ r ih =>
    rw [d,d,absDiff_bit,absDiff_bit,ih i (fun j hj => same j (by omega)),
      ih (i+1) (fun j hj => by
        simpa [Nat.add_assoc,Nat.add_comm 1 j] using same (j+1) (by omega))]

private def diag (a : Nat → Nat) (n i : Nat) : Nat := d a i (n-i)%2

/-- Taking temporal differences along a diagonal moves its endpoint
backward, at the level of parity. -/
private theorem earlier_diag (a : Nat → Nat) (n r i : Nat) (fit : i+r≤n) :
    d (diag a n) r i%2=diag a (n-r) i := by
  induction r generalizing i with
  | zero => simp [d,diag]
  | succ r ih =>
    rw [d,absDiff_bit,ih i (by omega),ih (i+1) (by omega)]
    unfold diag
    have step := absDiff_bit (d a i (n-r-(i+1))) (d a i (n-r-(i+1)+1))
    change d a (i+1) (n-r-(i+1))%2 =
      (d a i (n-r-(i+1))%2+d a i (n-r-(i+1)+1)%2)%2 at step
    rw [show n-r-(i+1)+1=n-r-i by omega] at step
    rw [show n-(r+1)-i=n-r-(i+1) by omega]
    omega

private theorem phase_shift (D b c : Nat) (pos : 0<D) (hc : c<D) :
    ∃ q, q<D ∧ (b+q)%D=c := by
  have rem := Nat.mod_lt b pos
  by_cases le : b%D≤c
  · refine ⟨c-b%D,by omega,?_⟩
    rw [Nat.add_mod,Nat.mod_eq_of_lt (by omega : c-b%D<D),
      show b%D+(c-b%D)=c by omega,Nat.mod_eq_of_lt hc]
  · refine ⟨D-(b%D-c),by omega,?_⟩
    rw [Nat.add_mod,Nat.mod_eq_of_lt (by omega : D-(b%D-c)<D),
      show b%D+(D-(b%D-c))=c+D by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hc]

/-- If a real endpoint diagonal has a nonzero parity word of length L
bracketed by two D-site zero collars, some earlier endpoint, fewer than D
steps away, has odd entries in all D depth residue classes. All witnesses
are within the original word enlarged by D−1 on the left, and have valid
depths in that earlier diagonal. Here D=2^w. -/
theorem diagonal_pascal_peak (a : Nat → Nat) (w n b L : Nat)
    (roomLeft : 2^w≤b) (roomRight : b+L+2^w≤n+1)
    (left : ∀ j<2^w, d a (b-2^w+j) (n-(b-2^w+j))%2=0)
    (right : ∀ j<2^w, d a (b+L+j) (n-(b+L+j))%2=0)
    (hit : ∃ j<L, d a (b+j) (n-(b+j))%2=1) :
    ∃ r, r<2^w ∧ ∀ c<2^w, ∃ i,
      b-(2^w-1)≤i ∧ i<b+L ∧ i≤n-r ∧ i%2^w=c ∧
        d a i (n-r-i)%2=1 := by
  let D := 2^w
  have pos : 0<D := Nat.pow_pos (by decide)
  let u (j : Nat) := if j<L then diag a n (b+j) else 0
  have bits (j : Nat) : u j≤1 := by
    unfold u
    split
    · unfold diag; omega
    · omega
  have tail (j : Nat) (hj : L≤j) : u j=0 := by
    unfold u
    rw [ite_eq_right (by omega)]
  obtain ⟨j,jl,jo⟩ := hit
  have nonzero : u j=1 := by
    unfold u
    rw [ite_eq_left jl]
    exact jo
  obtain ⟨r,hr,peak⟩ := pascal_peak u w L bits tail ⟨j,nonzero⟩
  refine ⟨r,hr,?_⟩
  intro c hc
  obtain ⟨q,hq,shift⟩ := phase_shift D (b-r) c pos hc
  obtain ⟨s,phase,odd⟩ := peak q hq
  have support : s<L+r := by
    apply Nat.lt_of_not_ge
    intro out
    rw [rightIter_support u L r s tail out] at odd
    omega
  let i := b+s-r
  have fit : i+r≤n := by dsimp [i]; omega
  have low : b-(D-1)≤i := by dsimp [i]; omega
  have upper : i<b+L := by dsimp [i]; omega
  have residue : i%D=c := by
    have e : i=b-r+s := by dsimp [i]; omega
    rw [e,Nat.add_mod,phase]
    rw [Nat.add_mod,Nat.mod_eq_of_lt hq] at shift
    exact shift
  have agreement (t : Nat) (ht : t≤r) :
      padded u b (i+t)%2=diag a n (i+t)%2 := by
    have lo : b-D≤i+t := by omega
    have hi : i+t<b+L+D := by omega
    unfold padded
    by_cases hb : b≤i+t
    · rw [ite_eq_left hb]
      unfold u
      by_cases core : i+t-b<L
      · rw [ite_eq_left core,show b+(i+t-b)=i+t by omega]
      · rw [ite_eq_right core]
        have z := right (i+t-(b+L)) (by omega)
        rw [show b+L+(i+t-(b+L))=i+t by omega] at z
        change diag a n (i+t)=0 at z
        rw [z]
    · rw [ite_eq_right hb]
      have z := left (i+t-(b-D)) (by omega)
      rw [show b-D+(i+t-(b-D))=i+t by omega] at z
      change diag a n (i+t)=0 at z
      rw [z]
  have moved := rightIter_padded u b r s (by omega)
  change rightIter u r s%2=d (padded u b) r i%2 at moved
  rw [moved,parity_congr (padded u b) (diag a n) r i agreement,earlier_diag a n r i fit] at odd
  exact ⟨i,low,upper,by omega,residue,odd⟩

end Conjecture.PascalPeak
