import Conjecture.HexParity
import Conjecture.PascalPeak

namespace Conjecture.PackedHex

/-- Odd depths on a single diagonal, restricted to a closed depth interval. -/
def oddDepths (a : Nat → Nat) (n L U : Nat) : List Nat :=
  (List.range (U+1)).filter fun t => decide (L≤t ∧ t≤n ∧ d a t (n-t)%2=1)

private theorem flat_length {α β : Type} (xs : List α) (f : α → List β) (k : Nat)
    (bound : ∀ x∈xs, (f x).length≤k) : (xs.flatMap f).length≤xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have one := bound x (by simp)
    have rest := ih (fun y hy => bound y (by simp [hy]))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

/-- Separated odd seeds on one diagonal have disjoint parity hexagons.
A nearby diagonal therefore contains at least their combined mass divided
by the width of the endpoint band. The depth count is restricted to the
seed interval enlarged by one hexagonal radius on each end. -/
theorem packed_hex_peak (a : Nat → Nat) (w e L U B : Nat) (r : Fin B → Nat)
    (bounds : ∀ j, L≤r j ∧ r j≤U ∧ r j≤e)
    (axes : ∀ j, 2^w-1≤r j ∧ 2^w-1≤e-r j)
    (odd : ∀ j, d a (r j) (e-r j)%2=1)
    (separated : ∀ j k, j≠k → 2*2^w≤absDiff (r j) (r k)) :
    ∃ n, absDiff e n<2^w ∧
      B*3^w≤(2*2^w-1)*(oddDepths a n (L-(2^w-1)) (U+(2^w-1))).length := by
  let D := 2^w
  let M := 3^w
  have pos : 0<D := Nat.pow_pos (by decide)
  have mp : 0<M := Nat.pow_pos (by decide)
  have witnesses (j : Fin B) := HexParity.hex_parity_witnesses a w (r j) (e-r j)
    (axes j).1 (axes j).2 (odd j)
  let g (j : Fin B) := Classical.choose (witnesses j)
  have good (j : Fin B) := Classical.choose_spec (witnesses j)
  let p (j : Fin (B*M)) : Fin B :=
    ⟨j.val/M,(Nat.div_lt_iff_lt_mul mp).2 j.isLt⟩
  let q (j : Fin (B*M)) : Fin M := ⟨j.val%M,Nat.mod_lt _ mp⟩
  let f (j : Fin (B*M)) : Nat × Nat :=
    ((g (p j) (q j)).1,(g (p j) (q j)).1+(g (p j) (q j)).2)
  have depth (j : Fin (B*M)) : absDiff (r (p j)) (f j).1≤D-1 :=
    (good (p j)).2.2 (q j) |>.2.1
  have inj : Function.Injective f := by
    intro j k eq
    have eqr := congrArg Prod.fst eq
    have a := depth j
    have b := depth k
    have pe : p j=p k := by
      apply Classical.byContradiction
      intro h
      have sep := separated (p j) (p k) h
      change 2*D≤absDiff (r (p j)) (r (p k)) at sep
      unfold absDiff at a b sep
      omega
    have eqg : g (p j) (q j)=g (p k) (q k) := by
      apply Prod.ext
      · exact eqr
      · have eqe := congrArg Prod.snd eq
        change (g (p j) (q j)).1+(g (p j) (q j)).2 =
          (g (p k) (q k)).1+(g (p k) (q k)).2 at eqe
        change (g (p j) (q j)).1=(g (p k) (q k)).1 at eqr
        omega
    rw [pe] at eqg
    have qe : q j=q k := (good (p k)).1 (congrArg (fun z : Nat × Nat => (z.1%2^w,z.2%2^w)) eqg)
    have pv := congrArg Fin.val pe
    have qv := congrArg Fin.val qe
    change j.val/M=k.val/M at pv
    change j.val%M=k.val%M at qv
    apply Fin.ext
    have ex := Nat.mod_add_div j.val M
    have ey := Nat.mod_add_div k.val M
    rw [pv,qv] at ex
    omega
  let ends := List.range' (e-(D-1)) (e+D-(e-(D-1)))
  let depths (n : Nat) := oddDepths a n (L-(D-1)) (U+(D-1))
  let cells (n : Nat) := (depths n).map (fun t => (t,n))
  have endpoint_mem (n : Nat) : n∈ends ↔ absDiff e n<D := by
    simp only [ends,List.mem_range',Nat.one_mul]
    unfold absDiff
    constructor
    · rintro ⟨i,hi,rfl⟩
      omega
    · intro h
      exact ⟨n-(e-(D-1)),by omega,by omega⟩
  have cover : (List.finRange (B*M)).map f ⊆ ends.flatMap cells := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
    obtain ⟨bit,near,_,ne⟩ := (good (p j)).2.2 (q j)
    have sb := bounds (p j)
    have ne' : absDiff e (f j).2≤D-1 := by
      change absDiff (r (p j)+(e-r (p j))) (f j).2≤D-1 at ne
      rw [show r (p j)+(e-r (p j))=e by omega] at ne
      exact ne
    have dr := depth j
    unfold absDiff at dr
    apply List.mem_flatMap.mpr
    refine ⟨(f j).2,(endpoint_mem _).2 (by omega),?_⟩
    apply List.mem_map.mpr
    refine ⟨(f j).1,?_ , by cases f j; rfl⟩
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (by omega),?_⟩
    apply decide_eq_true
    have order : (f j).1≤(f j).2 := by simp [f]
    have col : (f j).2-(f j).1=(g (p j) (q j)).2 := by simp [f]
    exact ⟨by omega,order,by rw [col]; exact bit⟩
  have nd : ((List.finRange (B*M)).map f).Nodup := by
    apply (List.nodup_finRange _).map
    intro j k ne eq
    exact ne (inj eq)
  have total := nd.length_le_of_subset cover
  simp only [List.length_map,List.length_finRange] at total
  apply Classical.byContradiction
  intro absent
  by_cases bz : B=0
  · exact absent ⟨e,by simp [absDiff,pos,D],by simp [bz]⟩
  have bm : 0<B*M := Nat.mul_pos (by omega) mp
  have cap : ∀ n∈ends, (cells n).length≤(B*M-1)/(2*D-1) := by
    intro n hn
    have h := Nat.lt_of_not_ge (fun h => absent ⟨n,(endpoint_mem _).1 hn,h⟩)
    change (2*D-1)*(depths n).length<B*M at h
    simp only [cells,List.length_map]
    apply (Nat.le_div_iff_mul_le (show 0<2*D-1 by omega)).2
    rw [Nat.mul_comm]
    omega
  have upper := flat_length ends cells ((B*M-1)/(2*D-1)) cap
  have len : ends.length≤2*D-1 := by
    simp only [ends,List.length_range']
    omega
  have mul := Nat.mul_le_mul_right ((B*M-1)/(2*D-1)) len
  have div := Nat.mod_add_div (B*M-1) (2*D-1)
  omega

private theorem oddDepths_mono (a : Nat → Nat) (n L U L' U' : Nat)
    (lo : L'≤L) (hi : U≤U') :
    (oddDepths a n L U).length≤(oddDepths a n L' U').length := by
  apply (List.Nodup.sublist (List.filter_sublist ..) List.nodup_range).length_le_of_subset
  intro t ht
  obtain ⟨rng,ok⟩ := List.mem_filter.mp ht
  have h := of_decide_eq_true ok
  have hr := List.mem_range.mp rng
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true ⟨by omega,h.2⟩⟩

/-- A single interior odd entry either has a finite core delimited by zero
collars, producing a full dyadic set of depth residues, or has sufficiently
many separated odd neighbours for hexagonal packing. -/
theorem local_peak_dichotomy (a : Nat → Nat) (w s B : Nat)
    (hp : 0<B) (room : 2*(4*2^w*B)≤s)
    (odd : d a s (2*(4*2^w*B))%2=1) :
    let D := 2^w
    let R := 4*D*B
    let e := s+2*R
    ∃ n, absDiff e n<D ∧
      (D≤(oddDepths a n (s-R-D) (s+R+D)).length ∨
        B*3^w≤(2*D-1)*(oddDepths a n (s-R-D) (s+R+D)).length) := by
  dsimp only
  let D := 2^w
  let T := 4*D
  let R := T*B
  let e := s+2*R
  change 2*R≤s at room
  change d a s (2*R)%2=1 at odd
  change ∃ n, absDiff e n<D ∧
      (D≤(oddDepths a n (s-R-D) (s+R+D)).length ∨
        B*3^w≤(2*D-1)*(oddDepths a n (s-R-D) (s+R+D)).length)
  have pos : 0<D := Nat.pow_pos (by decide)
  have tr : T≤R := by
    simpa [R] using Nat.mul_le_mul_left T (show 1≤B by omega)
  have t_eq : T=4*D := rfl
  have blocks (j : Fin B) : T*j.val+T≤R := by
    have le := Nat.mul_le_mul_left T (show j.val+1≤B from j.isLt)
    simpa only [Nat.mul_succ,R] using le
  let start (base : Nat) (j : Fin B) := base+T*j.val
  let hit (base : Nat) := ∀ j : Fin B, ∃ k, k<D ∧
    d a (start base j+k) (e-(start base j+k))%2=1
  have packing (base : Nat) (lo : s-R≤base) (hi : base≤s+D)
      (all : hit base) : ∃ n, absDiff e n<D ∧
        B*3^w≤(2*D-1)*(oddDepths a n (s-R-D) (s+R+D)).length := by
    let k (j : Fin B) := Classical.choose (all j)
    have good (j : Fin B) := Classical.choose_spec (all j)
    let r (j : Fin B) := start base j+k j
    have bound (j : Fin B) : s-R≤r j ∧ r j≤s+R ∧ r j≤e := by
      have h := blocks j
      have hk := (good j).1
      change k j<D at hk
      dsimp [r,start,e]
      omega
    have axes (j : Fin B) : D-1≤r j ∧ D-1≤e-r j := by
      have := bound j
      dsimp [e] at *
      omega
    have sep (j l : Fin B) (ne : j≠l) : 2*D≤absDiff (r j) (r l) := by
      have neq : j.val≠l.val := fun h => ne (Fin.ext h)
      have hj := (good j).1
      have hl := (good l).1
      change k j<D at hj
      change k l<D at hl
      unfold absDiff
      dsimp [r,start]
      rcases Nat.lt_or_gt_of_ne neq with lt|gt
      · have le := Nat.mul_le_mul_left T (show j.val+1≤l.val by omega)
        rw [Nat.mul_succ] at le
        omega
      · have le := Nat.mul_le_mul_left T (show l.val+1≤j.val by omega)
        rw [Nat.mul_succ] at le
        omega
    obtain ⟨n,near,peak⟩ := packed_hex_peak a w e (s-R) (s+R) B r
      bound axes (fun j => (good j).2) sep
    refine ⟨n,near,Nat.le_trans peak (Nat.mul_le_mul_left _ ?_)⟩
    exact oddDepths_mono a n _ _ _ _ (by omega) (by omega)
  by_cases left : hit (s-R)
  · obtain ⟨n,h,p⟩ := packing (s-R) (by omega) (by omega) left
    exact ⟨n,h,Or.inr p⟩
  by_cases right : hit (s+D)
  · obtain ⟨n,h,p⟩ := packing (s+D) (by omega) (by omega) right
    exact ⟨n,h,Or.inr p⟩
  have zero (base : Nat) (missing : ¬hit base) :
      ∃ j : Fin B, ∀ k<D, d a (start base j+k) (e-(start base j+k))%2=0 := by
    apply Classical.byContradiction
    intro hz
    apply missing
    intro j
    apply Classical.byContradiction
    intro ha
    apply hz
    refine ⟨j,?_⟩
    intro k hk
    by_cases zz : d a (start base j+k) (e-(start base j+k))%2=0
    · exact zz
    · exact False.elim (ha ⟨k,hk,by omega⟩)
  obtain ⟨j,jzero⟩ := zero (s-R) left
  obtain ⟨l,lzero⟩ := zero (s+D) right
  let b := start (s-R) j+D
  let c := start (s+D) l
  have blo : s-R+D≤b := by dsimp [b,start]; omega
  have bup : b≤s := by have := blocks j; dsimp [b,start]; omega
  have clo : s<c := by dsimp [c,start]; omega
  have cup : c+D≤s+R := by have := blocks l; dsimp [c,start]; omega
  obtain ⟨t,ht,peak⟩ := PascalPeak.diagonal_pascal_peak a w e b (c-b)
    (by omega) (by dsimp [e]; omega)
    (by intro k hk; have z := jzero k hk; rw [show b-D=start (s-R) j by dsimp [b]; omega]; exact z)
    (by intro k hk; rw [show b+(c-b)=c by omega]; exact lzero k hk)
    (by refine ⟨s-b,by omega,?_⟩; rw [show b+(s-b)=s by omega]; simpa [e] using odd)
  refine ⟨e-t,by unfold absDiff; omega,Or.inl ?_⟩
  let f (j : Fin D) := Classical.choose (peak j.val j.isLt)
  have fg (j : Fin D) := Classical.choose_spec (peak j.val j.isLt)
  have inj : Function.Injective f := by
    intro j l eq
    apply Fin.ext
    have hj := (fg j).2.2.2.1
    have hl := (fg l).2.2.2.1
    change f j%D=j.val at hj
    change f l%D=l.val at hl
    rw [eq] at hj
    omega
  have nd : ((List.finRange D).map f).Nodup := by
    apply (List.nodup_finRange _).map
    intro j l ne eq
    exact ne (inj eq)
  have sub : (List.finRange D).map f ⊆ oddDepths a (e-t) (s-R-D) (s+R+D) := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨lo,hi,valid,_,bit⟩ := fg j
    change b-(D-1)≤f j at lo
    change f j<b+(c-b) at hi
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (by omega),decide_eq_true ⟨by omega,valid,bit⟩⟩
  simpa only [List.length_map,List.length_finRange] using nd.length_le_of_subset sub

end Conjecture.PackedHex
