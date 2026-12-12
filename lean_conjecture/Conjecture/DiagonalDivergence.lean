import Conjecture.Residues

namespace Conjecture.DiagonalDivergence

/-- Interchanging temporal and spatial differences is valid modulo two. -/
private theorem temporal_swap (a : Nat → Nat) (s i t k : Nat) :
    d (fun j => d a (s+j) i) t k % 2 = d a (s+k) (i+t) % 2 := by
  induction t generalizing k with
  | zero => simp [d]
  | succ t ih =>
    rw [d, absDiff_bit, ih, ih]
    have step := absDiff_bit (d a (s+k) (i+t)) (d a (s+k) (i+t+1))
    change d a (s+k+1) (i+t) % 2 =
      (d a (s+k) (i+t)%2+d a (s+k) (i+t+1)%2)%2 at step
    rw [show s+(k+1)=s+k+1 by omega, step, show i+(t+1)=i+t+1 by omega]
    omega

/-- The dyadic stride identity, on a bounded reversed word. -/
private theorem reverse_stride (a : Nat → Nat) (w N t j : Nat)
    (inside : 2^w*(j+t) ≤ N) :
    d (fun k => a (N-2^w*k)) t j % 2 =
      d a (2^w*t) (N-2^w*(j+t)) % 2 := by
  induction t generalizing j with
  | zero => simp [d]
  | succ t ih =>
    have split : 2^w*(j+(t+1))=2^w*(j+t)+2^w := by
      rw [show j+(t+1)=(j+t)+1 by omega, Nat.mul_succ]
    have shift : 2^w*(j+1+t)=2^w*(j+(t+1)) := by rw [show j+1+t=j+(t+1) by omega]
    have bound : 2^w*(j+t)+2^w≤N := by rw [← split]; exact inside
    have left : 2^w*(j+t)≤N := Nat.le_trans (Nat.le_add_right _ _) bound
    have right : 2^w*(j+1+t)≤N := by rw [shift]; exact inside
    rw [d, absDiff_bit, ih j left, ih (j+1) right, shift,
      Nat.mul_succ (2^w) t, frobenius_jump]
    rw [show N-2^w*(j+(t+1))+2^w=N-2^w*(j+t) by rw [split]; omega]
    omega

private theorem even_cone (a : Nat → Nat) (r i : Nat)
    (all : ∀ j, j≤r → a (i+j)%2=0) : d a r i%2=0 := by
  induction r generalizing i with
  | zero => simpa [d] using all 0 (by decide)
  | succ r ih =>
    rw [d, absDiff_bit, ih i (fun j hj => all j (by omega)),
      ih (i+1) (fun j hj => by
        simpa [Nat.add_assoc,Nat.add_comm 1 j] using all (j+1) (by omega))]

/-- A cone with only its leftmost bit possibly nonzero preserves that bit. -/
private theorem left_bit (a : Nat → Nat) (r i : Nat)
    (all : ∀ j, 0<j → j≤r → a (i+j)%2=0) :
    d a r i%2=a i%2 := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih =>
    rw [d, absDiff_bit, ih i (fun j hp hj => all j hp (by omega)),
      even_cone a r (i+1) (fun j hj => by
        simpa [Nat.add_assoc,Nat.add_comm 1 j] using all (j+1) (by omega) (by omega))]
    omega

/-- If the left temporal trace has no nonzero bit off the dyadic grid,
its spatial word is constant in each aligned block of that width. -/
private theorem constant_blocks (z : Nat → Nat) (v M : Nat)
    (zeros : ∀ j, j≤M → j%2^v≠0 → d z j 0%2=0) :
    ∀ j, j≤M → z j%2=z (2^v*(j/2^v))%2 := by
  let Q := 2^v
  let y := fun j => d z j 0
  have pos : 0<Q := Nat.pow_pos (by decide)
  have preserved (k j : Nat) (bound : Q*k+j≤M) (off : j%Q≠0) :
      d y (Q*k) j%2=0 := by
    induction k generalizing j with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, d] at bound ⊢
      exact zeros j bound off
    | succ k ih =>
      rw [Nat.mul_succ] at bound ⊢
      rw [show Q=2^v by rfl, frobenius_jump]
      change (d y (Q*k) j%2+d y (Q*k) (j+Q)%2)%2=0
      rw [ih j (by omega) off, ih (j+Q) (by omega) (by rwa [Nat.add_mod_right])]
  intro j hj
  have div := Nat.mod_add_div j Q
  have rem := Nat.mod_lt j pos
  have left := temporal_swap z 0 0 j 0
  have right := temporal_swap z 0 0 (Q*(j/Q)) 0
  simp only [Nat.zero_add,d] at left right
  change d y j 0%2=z j%2 at left
  change d y (Q*(j/Q)) 0%2=z (Q*(j/Q))%2 at right
  rw [← left, ← right]
  have split : j=Q*(j/Q)+j%Q := by omega
  conv => lhs; rw [split, d_restart]
  apply left_bit
  intro t ht ht'
  simpa only [Nat.zero_add] using preserved (j/Q) t (by omega) (by
    rw [Nat.mod_eq_of_lt (by omega : t<Q)]; omega)

/-- Two-color strings of consecutive primes at arbitrarily late indices. -/
def TwoColorRuns : Prop :=
  ∀ L C b, (b=1 ∨ b=3) → ∃ k, C≤k ∧ ∀ j<L, nthPrime (k+j+1)%4=b

/-- Three monochromatic strings with alternating colors force a new
nonzero dyadic-valuation band on every sufficiently late terminal diagonal. -/
private theorem band (runs : TwoColorRuns) (w : Nat) :
    ∃ v T, 0<v ∧ ∀ N, T≤N → ∃ t, t≤N ∧
      2^w ∣ t ∧ ¬ (2^(w+v) ∣ t) ∧ d primeColor t (N-t)%2=1 := by
  let D := 2^w
  have posD : 0<D := Nat.pow_pos (by decide)
  obtain ⟨a,_,runA⟩ := runs D 0 1 (Or.inl rfl)
  obtain ⟨b,hab,runB⟩ := runs D (a+D) 3 (Or.inr rfl)
  obtain ⟨c,hbc,runC⟩ := runs D (b+D) 1 (Or.inl rfl)
  let v := c+D+1
  let Q := 2^v
  have posQ : 0<Q := Nat.pow_pos (by decide)
  have span : c+D<Q := by
    have bound : v<Q := Nat.lt_two_pow_self
    dsimp [v] at bound
    omega
  refine ⟨v,c+D,by dsimp [v]; omega,?_⟩
  intro N hN
  apply Classical.byContradiction
  intro absent
  let z := fun j => primeColor (N-D*j)
  have zero (j : Nat) (hj : j≤N/D) (off : j%Q≠0) : d z j 0%2=0 := by
    have size : D*j≤N := by
      have le := Nat.mul_le_mul_left D hj
      have div := Nat.mod_add_div N D
      omega
    have nz : ¬ (2^(w+v) ∣ D*j) := by
      rw [Nat.pow_add]
      change ¬ (D*Q ∣ D*j)
      rintro ⟨u,eq⟩
      rw [Nat.mul_assoc] at eq
      have e := Nat.eq_of_mul_eq_mul_left posD eq
      exact off (Nat.mod_eq_zero_of_dvd ⟨u,e⟩)
    have stride := reverse_stride primeColor w N j 0 (by simpa [D] using size)
    change d z j 0%2=d primeColor (D*j) (N-D*(0+j))%2 at stride
    rw [Nat.zero_add] at stride
    by_cases eq : d z j 0%2=0
    · exact eq
    · exact False.elim (absent ⟨D*j,size,⟨j,rfl⟩,nz,by omega⟩)
  have blocks := constant_blocks z v (N/D) zero
  have loc (s : Nat) (hs : s≤N) :
      D*((N-s)/D)≤N ∧ s≤N-D*((N-s)/D) ∧ N-D*((N-s)/D)<s+D := by
    have div := Nat.mod_add_div (N-s) D
    have rem := Nat.mod_lt (N-s) posD
    omega
  have sample (s b' : Nat) (hs : s≤N)
      (word : ∀ j<D, nthPrime (s+j+1)%4=b') :
      z ((N-s)/D)%2=b'/2 := by
    obtain ⟨lo,low,high⟩ := loc s hs
    have col := word (N-D*((N-s)/D)-s) (by omega)
    rw [show s+(N-D*((N-s)/D)-s)+1=N-D*((N-s)/D)+1 by omega] at col
    change (nthPrime (N-D*((N-s)/D)+1)/2)%2=b'/2
    omega
  let x := (N-a)/D
  let y := (N-b)/D
  let z' := (N-c)/D
  have ca : z x%2=0 := sample a 1 (by omega) runA
  have cb : z y%2=1 := sample b 3 (by omega) runB
  have cc : z z'%2=0 := sample c 1 (by omega) runC
  have xy : y≤x := Nat.div_le_div_right (by omega)
  have yz : z'≤y := Nat.div_le_div_right (by omega)
  have bx : x≤N/D := Nat.div_le_div_right (Nat.sub_le _ _)
  have by' : y≤N/D := by omega
  have bz : z'≤N/D := by omega
  have near : x<z'+Q := by
    obtain ⟨_,la,ha⟩ := loc a (by omega)
    obtain ⟨_,lc,hc⟩ := loc c (by omega)
    change a≤N-D*x at la
    change N-D*z'<c+D at hc
    have dx := (loc a (by omega)).1
    have dz := (loc c (by omega)).1
    change D*x≤N at dx
    change D*z'≤N at dz
    apply Nat.lt_of_not_ge
    intro far
    have mul := Nat.mul_le_mul_left D far
    rw [Nat.mul_add] at mul
    have qle : Q≤D*Q := by
      simpa using Nat.mul_le_mul_right Q (show 1≤D by omega)
    omega
  have qxy : y/Q≤x/Q := Nat.div_le_div_right xy
  have qyz : z'/Q≤y/Q := Nat.div_le_div_right yz
  have close : x/Q≤z'/Q+1 := by
    have ex := Nat.mod_add_div x Q
    have ez := Nat.mod_add_div z' Q
    have rz := Nat.mod_lt z' posQ
    apply Nat.le_of_not_gt
    intro bad
    have mul := Nat.mul_le_mul_left Q (show z'/Q+2≤x/Q by omega)
    rw [Nat.mul_add] at mul
    omega
  have eq : x/Q=y/Q ∨ y/Q=z'/Q := by omega
  have ba := blocks x bx
  have bb := blocks y by'
  have bc := blocks z' bz
  change z x%2=z (Q*(x/Q))%2 at ba
  change z y%2=z (Q*(y/Q))%2 at bb
  change z z'%2=z (Q*(z'/Q))%2 at bc
  rcases eq with eq|eq
  · rw [eq] at ba
    omega
  · rw [eq] at bb
    omega

/-- Collect charges in successively higher and disjoint valuation bands. -/
private theorem collect (runs : TwoColorRuns) (w K : Nat) :
    ∃ T, ∀ N, T≤N → ∃ f : Fin K → Nat, Function.Injective f ∧
      ∀ j, 0<f j ∧ f j≤N ∧ 2^w ∣ f j ∧ d primeColor (f j) (N-f j)%2=1 := by
  induction K generalizing w with
  | zero =>
    refine ⟨0,fun N _ => ⟨fun _ => 0,?_,?_⟩⟩
    · intro j
      exact Fin.elim0 j
    · intro j
      exact Fin.elim0 j
  | succ K ih =>
    obtain ⟨v,T,_,new⟩ := band runs w
    obtain ⟨U,old⟩ := ih (w+v)
    refine ⟨max T U,fun N hN => ?_⟩
    obtain ⟨t,ht,hd,hn,odd⟩ := new N (by omega)
    obtain ⟨g,inj,good⟩ := old N (by omega)
    let f (j : Fin (K+1)) : Nat :=
      if zero : j.val=0 then t else g ⟨j.val-1,by have := j.isLt; omega⟩
    have tp : 0<t := by
      apply Nat.pos_of_ne_zero
      intro eq
      exact hn (eq ▸ Nat.dvd_zero _)
    have less : 2^w ∣ 2^(w+v) := by
      rw [Nat.pow_add]; exact Nat.dvd_mul_right _ _
    refine ⟨f,?_,?_⟩
    · intro j l eq
      apply Fin.ext
      by_cases jz : j.val=0 <;> by_cases lz : l.val=0
      · omega
      · have eq' : t=g ⟨l.val-1,by have := l.isLt; omega⟩ := by
          simpa only [f,dite_eq_left jz,dite_eq_right lz] using eq
        exact False.elim (hn (eq' ▸ (good _).2.2.1))
      · have eq' : g ⟨j.val-1,by have := j.isLt; omega⟩=t := by
          simpa only [f,dite_eq_right jz,dite_eq_left lz] using eq
        exact False.elim (hn (eq' ▸ (good _).2.2.1))
      · have eq' : g ⟨j.val-1,by have := j.isLt; omega⟩ =
          g ⟨l.val-1,by have := l.isLt; omega⟩ := by
            simpa only [f,dite_eq_right jz,dite_eq_right lz] using eq
        have e := congrArg Fin.val (inj eq')
        change j.val-1=l.val-1 at e
        omega
    · intro j
      by_cases eq : j.val=0
      · simpa only [f,dite_eq_left eq] using And.intro tp (And.intro ht (And.intro hd odd))
      · have h := good ⟨j.val-1,by have := j.isLt; omega⟩
        simpa only [f,dite_eq_right eq] using And.intro h.1 (And.intro h.2.1
          (And.intro (Nat.dvd_trans less h.2.2.1) h.2.2.2))

/-- Under the two-color prime-string hypothesis, the number of odd entries
on every sufficiently late right diagonal diverges, even after omitting
any fixed initial number of rows. No rate of divergence is asserted. -/
theorem prime_diagonal_divergence (runs : TwoColorRuns) (r K : Nat) :
    ∃ T, ∀ n, T≤n → ∃ f : Fin K → Nat, Function.Injective f ∧
      ∀ j, r≤f j ∧ f j≤n ∧ h (f j) (n-f j)%2=1 := by
  let w := r+1
  have large : r+1≤2^w := Nat.le_of_lt Nat.lt_two_pow_self
  obtain ⟨T,all⟩ := collect runs w K
  refine ⟨T,fun n hn => ?_⟩
  obtain ⟨g,inj,good⟩ := all (n+1) (by omega)
  let f := fun j => g j-1
  refine ⟨f,?_,?_⟩
  · intro j k eq
    have pj := (good j).1
    have pk := (good k).1
    exact inj (by change g j-1=g k-1 at eq; omega)
  · intro j
    obtain ⟨pos,le,dvd,odd⟩ := good j
    have size := Nat.le_of_dvd pos dvd
    change r≤g j-1 ∧ g j-1≤n ∧ h (g j-1) (n-(g j-1))%2=1
    refine ⟨by omega,by omega,?_⟩
    rw [halfRow_color,bitRow_exact,show g j-1+1=g j by omega,
      show n-(g j-1)=n+1-g j by omega]
    exact odd

end Conjecture.DiagonalDivergence
