import Conjecture.DiagonalProjection

namespace Conjecture.HexParity

private def residue (D : Nat) (p : Nat × Nat) : Nat × Nat :=
  (p.1%D,p.2%D)

private def within (R : Nat) (p q : Nat × Nat) : Prop :=
  absDiff p.1 q.1 ≤ R ∧ absDiff p.2 q.2 ≤ R ∧
    absDiff (p.1+p.2) (q.1+q.2) ≤ R

private theorem within_chain (R T : Nat) (p q s : Nat × Nat)
    (h : within R p q) (h' : within T q s) : within (R+T) p s := by
  unfold within absDiff at *
  omega

private theorem mod_eq_of_close (D x y : Nat) (lo : x≤y)
    (close : y<x+D) (eq : x%D=y%D) : x=y := by
  have qle := Nat.div_le_div_right (c := D) lo
  have a := Nat.mod_add_div x D
  have b := Nat.mod_add_div y D
  by_cases qe : x/D=y/D
  · rw [qe,eq] at a
    exact a.symm.trans b
  · have mul := Nat.mul_le_mul_left D (show x/D+1≤y/D by omega)
    rw [Nat.mul_succ] at mul
    omega

private theorem add_ne (D x : Nat) (hp : 0<D) :
    (x+D)%(2*D)≠x%(2*D) := by
  intro eq
  have e := mod_eq_of_close (2*D) x (x+D) (by omega) (by omega) eq.symm
  omega

private theorem sub_ne (D x : Nat) (hp : 0<D) (hx : D≤x) :
    (x-D)%(2*D)≠x%(2*D) := by
  have ne := add_ne D (x-D) hp
  rw [Nat.sub_add_cancel hx] at ne
  exact ne.symm

private theorem sub_same (D x : Nat) (hx : D≤x) : (x-D)%D=x%D := by
  rw [← Nat.add_mod_right (x-D) D, Nat.sub_add_cancel hx]

private theorem fst_ne {D : Nat} {p q : Nat × Nat}
    (ne : p.1%D≠q.1%D) : residue D p≠residue D q :=
  fun eq => ne (congrArg Prod.fst eq)

private theorem snd_ne {D : Nat} {p q : Nat × Nat}
    (ne : p.2%D≠q.2%D) : residue D p≠residue D q :=
  fun eq => ne (congrArg Prod.snd eq)

private theorem pick_three (D : Nat) (p q s : Nat × Nat)
    (P : Nat × Nat → Prop) (hp : P p) (hq : P q) (hs : P s)
    (pq : residue D p≠residue D q) (ps : residue D p≠residue D s)
    (qs : residue D q≠residue D s) :
    ∃ f : Fin 3 → Nat × Nat, Function.Injective (fun j => residue D (f j)) ∧
      ∀ j, P (f j) := by
  let f (j : Fin 3) : Nat × Nat := if j.val=0 then p else if j.val=1 then q else s
  have e0 (j : Fin 3) (h : j.val=0) : f j=p := by
    dsimp [f]
    rw [ite_eq_left h]
  have e1 (j : Fin 3) (h : j.val=1) : f j=q := by
    dsimp [f]
    rw [ite_eq_right (by omega), ite_eq_left h]
  have e2 (j : Fin 3) (h : j.val=2) : f j=s := by
    dsimp [f]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have cases (j : Fin 3) : j.val=0 ∨ j.val=1 ∨ j.val=2 := by
    have := j.isLt
    omega
  refine ⟨f,?_,?_⟩
  · intro j l eq
    change residue D (f j)=residue D (f l) at eq
    apply Fin.ext
    rcases cases j with hj|hj|hj <;> rcases cases l with hl|hl|hl
    · omega
    · rw [e0 j hj,e1 l hl] at eq; exact False.elim (pq eq)
    · rw [e0 j hj,e2 l hl] at eq; exact False.elim (ps eq)
    · rw [e1 j hj,e0 l hl] at eq; exact False.elim (pq eq.symm)
    · omega
    · rw [e1 j hj,e2 l hl] at eq; exact False.elim (qs eq)
    · rw [e2 j hj,e0 l hl] at eq; exact False.elim (ps eq.symm)
    · rw [e2 j hj,e1 l hl] at eq; exact False.elim (qs eq.symm)
    · omega
  · intro j
    rcases cases j with h|h|h
    · rw [e0 j h]; exact hp
    · rw [e1 j h]; exact hq
    · rw [e2 j h]; exact hs

/-- Each odd site has three odd lifts (including itself), all distinct
modulo twice the stride but congruent modulo the stride. -/
private theorem branch (a : Nat → Nat) (w t i : Nat)
    (ht : 2^w≤t) (hi : 2^w≤i) (odd : d a t i%2=1) :
    ∃ f : Fin 3 → Nat × Nat,
      Function.Injective (fun j => residue (2*2^w) (f j)) ∧
      ∀ j, d a (f j).1 (f j).2%2=1 ∧
        residue (2^w) (f j)=residue (2^w) (t,i) ∧ within (2^w) (t,i) (f j) := by
  let D := 2^w
  have pos : 0<D := Nat.pow_pos (by decide)
  have forward := frobenius_jump a w t i
  have backward := frobenius_jump a w (t-D) i
  have side := frobenius_jump a w t (i-D)
  change d a (t+D) i%2=(d a t i%2+d a t (i+D)%2)%2 at forward
  change d a (t-D+D) i%2=(d a (t-D) i%2+d a (t-D) (i+D)%2)%2 at backward
  change d a (t+D) (i-D)%2=(d a t (i-D)%2+d a t (i-D+D)%2)%2 at side
  have ht' : D≤t := ht
  have hi' : D≤i := hi
  rw [Nat.sub_add_cancel ht'] at backward
  rw [Nat.sub_add_cancel hi'] at side
  have first : d a (t+D) i%2=1 ∨ d a t (i+D)%2=1 := by omega
  have second : d a (t-D) i%2=1 ∨ d a (t-D) (i+D)%2=1 := by omega
  have third : d a t (i-D)%2=1 ∨ d a (t+D) (i-D)%2=1 := by omega
  let P (p : Nat × Nat) :=
    d a p.1 p.2%2=1 ∧ residue D p=residue D (t,i) ∧ within D (t,i) p
  have base : P (t,i) := by
    refine ⟨odd,rfl,?_⟩
    simp [within,absDiff]
  have A (h : d a (t+D) i%2=1) : P (t+D,i) := by
    refine ⟨h,?_,?_⟩
    · simp [residue,Nat.add_mod_right]
    · unfold within absDiff; dsimp; omega
  have B (h : d a t (i+D)%2=1) : P (t,i+D) := by
    refine ⟨h,?_,?_⟩
    · simp [residue,Nat.add_mod_right]
    · unfold within absDiff; dsimp; omega
  have C (h : d a (t-D) i%2=1) : P (t-D,i) := by
    refine ⟨h,?_,?_⟩
    · simp [residue,sub_same D t ht']
    · unfold within absDiff; dsimp; omega
  have E (h : d a (t-D) (i+D)%2=1) : P (t-D,i+D) := by
    refine ⟨h,?_,?_⟩
    · simp [residue,sub_same D t ht',Nat.add_mod_right]
    · unfold within absDiff; dsimp; omega
  have F (h : d a t (i-D)%2=1) : P (t,i-D) := by
    refine ⟨h,?_,?_⟩
    · simp [residue,sub_same D i hi']
    · unfold within absDiff; dsimp; omega
  have G (h : d a (t+D) (i-D)%2=1) : P (t+D,i-D) := by
    refine ⟨h,?_,?_⟩
    · simp [residue,Nat.add_mod_right,sub_same D i hi']
    · unfold within absDiff; dsimp; omega
  change ∃ f : Fin 3 → Nat × Nat,
    Function.Injective (fun j => residue (2*D) (f j)) ∧ ∀ j, P (f j)
  rcases first with hA|hB
  · rcases third with hF|hG
    · exact pick_three (2*D) (t,i) (t+D,i) (t,i-D) P base (A hA) (F hF)
        (fst_ne (add_ne D t pos).symm) (snd_ne (sub_ne D i pos hi').symm)
        (fst_ne (add_ne D t pos))
    · exact pick_three (2*D) (t,i) (t+D,i) (t+D,i-D) P base (A hA) (G hG)
        (fst_ne (add_ne D t pos).symm) (fst_ne (add_ne D t pos).symm)
        (snd_ne (sub_ne D i pos hi').symm)
  · rcases second with hC|hE
    · exact pick_three (2*D) (t,i) (t,i+D) (t-D,i) P base (B hB) (C hC)
        (snd_ne (add_ne D i pos).symm) (fst_ne (sub_ne D t pos ht').symm)
        (snd_ne (add_ne D i pos))
    · exact pick_three (2*D) (t,i) (t,i+D) (t-D,i+D) P base (B hB) (E hE)
        (snd_ne (add_ne D i pos).symm) (fst_ne (sub_ne D t pos ht').symm)
        (fst_ne (sub_ne D t pos ht').symm)

private theorem residue_reduce {D M : Nat} {p q : Nat × Nat}
    (hd : D∣M) (eq : residue M p=residue M q) : residue D p=residue D q := by
  have left := congrArg (fun z => z.1%D) eq
  have right := congrArg (fun z => z.2%D) eq
  apply Prod.ext
  · simpa only [residue,Nat.mod_mod_of_dvd _ hd] using left
  · simpa only [residue,Nat.mod_mod_of_dvd _ hd] using right

private theorem expand (a : Nat → Nat) (w r i : Nat)
    (hr : 2^w-1≤r) (hi : 2^w-1≤i) (odd : d a r i%2=1) :
    ∃ f : Fin (3^w) → Nat × Nat,
      Function.Injective (fun j => residue (2^w) (f j)) ∧
      ∀ j, d a (f j).1 (f j).2%2=1 ∧ within (2^w-1) (r,i) (f j) := by
  induction w with
  | zero =>
    refine ⟨fun _ => (r,i),?_,?_⟩
    · intro j l _
      apply Fin.ext
      have hj := j.isLt
      have hl := l.isLt
      omega
    · intro _
      exact ⟨odd,by simp [within,absDiff]⟩
  | succ w ih =>
    let D := 2^w
    have pos : 0<D := Nat.pow_pos (by decide)
    have twice : 2^(w+1)=2*D := by rw [Nat.pow_succ]; simp [D,Nat.mul_comm]
    rw [twice] at hr hi
    obtain ⟨g,inj,good⟩ := ih (by omega) (by omega)
    have child (j : Fin (3^w)) :
        ∃ c : Fin 3 → Nat × Nat,
          Function.Injective (fun l => residue (2*D) (c l)) ∧
          ∀ l, d a (c l).1 (c l).2%2=1 ∧
            residue D (c l)=residue D (g j) ∧ within D (g j) (c l) := by
      have near := (good j).2
      change within (D-1) (r,i) (g j) at near
      unfold within absDiff at near
      exact branch a w (g j).1 (g j).2 (by dsimp [D] at *; omega)
        (by dsimp [D] at *; omega) (good j).1
    let c (j : Fin (3^w)) := Classical.choose (child j)
    have cgood (j : Fin (3^w)) := Classical.choose_spec (child j)
    let parent (j : Fin (3^(w+1))) : Fin (3^w) :=
      ⟨j.val/3,by
        have H : j.val<3^w*3 := Nat.lt_of_lt_of_eq j.isLt (Nat.pow_succ 3 w)
        omega⟩
    let digit (j : Fin (3^(w+1))) : Fin 3 := ⟨j.val%3,Nat.mod_lt _ (by decide)⟩
    let f (j : Fin (3^(w+1))) := c (parent j) (digit j)
    refine ⟨f,?_,?_⟩
    · intro j l eq
      have eqBig : residue (2*D) (f j)=residue (2*D) (f l) := by simpa only [twice] using eq
      have divides : D∣2*D := Nat.dvd_mul_left D 2
      have eqSmall := residue_reduce divides eqBig
      change residue D (c (parent j) (digit j))=residue D (c (parent l) (digit l)) at eqSmall
      rw [(cgood (parent j)).2 (digit j) |>.2.1,
        (cgood (parent l)).2 (digit l) |>.2.1] at eqSmall
      have pa : parent j=parent l := inj eqSmall
      change residue (2*D) (c (parent j) (digit j))=residue (2*D) (c (parent l) (digit l)) at eqBig
      rw [pa] at eqBig
      have di : digit j=digit l := (cgood (parent l)).1 eqBig
      have pe := congrArg Fin.val pa
      have de := congrArg Fin.val di
      change j.val/3=l.val/3 at pe
      change j.val%3=l.val%3 at de
      apply Fin.ext
      have ex := Nat.mod_add_div j.val 3
      have ey := Nat.mod_add_div l.val 3
      omega
    · intro j
      have old := (good (parent j)).2
      obtain ⟨new,_,near⟩ := (cgood (parent j)).2 (digit j)
      refine ⟨new,?_⟩
      have both := within_chain (D-1) D (r,i) (g (parent j)) (f j) old near
      rw [show D-1+D=2*D-1 by omega] at both
      simpa only [twice] using both

private theorem endpoint_residue {D : Nat} {p q : Nat × Nat} (pos : 0<D)
    (eq : (p.1%D,(p.1+p.2)%D)=(q.1%D,(q.1+q.2)%D)) :
    residue D p=residue D q := by
  have row := congrArg Prod.fst eq
  have ends := congrArg Prod.snd eq
  change p.1%D=q.1%D at row
  change (p.1+p.2)%D=(q.1+q.2)%D at ends
  rw [Nat.add_mod p.1 p.2 D,Nat.add_mod q.1 q.2 D,row] at ends
  have vp := Nat.mod_lt p.2 pos
  have vq := Nat.mod_lt q.2 pos
  apply Prod.ext
  · exact row
  · change p.2%D=q.2%D
    by_cases le : p.2%D≤q.2%D
    · have e := mod_eq_of_close D (q.1%D+p.2%D) (q.1%D+q.2%D)
        (by omega) (by omega) ends
      omega
    · have e := mod_eq_of_close D (q.1%D+q.2%D) (q.1%D+p.2%D)
        (by omega) (by omega) ends.symm
      omega

/-- Every odd site sufficiently far from the two axes yields at least
`3^w` odd witnesses in a radius `2^w−1` in row, column, and diagonal
endpoint. Their coordinate pairs, and their row/endpoint pairs, are
pairwise distinct modulo `2^w`. -/
theorem hex_parity_witnesses (a : Nat → Nat) (w r i : Nat)
    (hr : 2^w-1≤r) (hi : 2^w-1≤i) (odd : d a r i%2=1) :
    ∃ f : Fin (3^w) → Nat × Nat,
      Function.Injective (fun j => ((f j).1%2^w,(f j).2%2^w)) ∧
      Function.Injective (fun j => ((f j).1%2^w,((f j).1+(f j).2)%2^w)) ∧
      ∀ j, d a (f j).1 (f j).2%2=1 ∧
        absDiff r (f j).1≤2^w-1 ∧ absDiff i (f j).2≤2^w-1 ∧
        absDiff (r+i) ((f j).1+(f j).2)≤2^w-1 := by
  obtain ⟨f,inj,good⟩ := expand a w r i hr hi odd
  refine ⟨f,inj,?_,good⟩
  intro j l eq
  exact inj (endpoint_residue (Nat.pow_pos (by decide)) eq)

/-- The odd witnesses supplied by the hexagonal expansion can all be moved
to a later interval of exactly one dyadic period of diagonal endpoints.
Each returned pair is (depth, endpoint), with valid depth and with the
same fixed lower depth cut as in the original expansion. -/
theorem hex_parity_project (a : Nat → Nat) (w r i N : Nat)
    (hr : 2^w-1≤r) (hi : 2^w-1≤i) (odd : d a r i%2=1)
    (later : r+i+(2^w-1)≤N) :
    ∃ f : Fin (3^w) → Nat × Nat, Function.Injective f ∧
      ∀ j, r-(2^w-1)≤(f j).1 ∧ (f j).1≤(f j).2 ∧
        N≤(f j).2 ∧ (f j).2<N+2^w ∧ d a (f j).1 ((f j).2-(f j).1)%2=1 := by
  let D := 2^w
  have pos : 0<D := Nat.pow_pos (by decide)
  obtain ⟨g,_,inj,good⟩ := hex_parity_witnesses a w r i hr hi odd
  let endpoint (j : Fin (3^w)) := (g j).1+(g j).2
  let offset (e : Nat) := if N%D≤e%D then e%D-N%D else D-(N%D-e%D)
  let lift (e : Nat) := N+offset e
  have off_lt (e : Nat) : offset e<D := by
    have he := Nat.mod_lt e pos
    have hn := Nat.mod_lt N pos
    unfold offset
    split <;> omega
  have lift_bounds (e : Nat) : N≤lift e ∧ lift e<N+D := by
    have := off_lt e
    dsimp [lift]
    omega
  have lift_phase (e : Nat) : (lift e)%D=e%D := by
    have he := Nat.mod_lt e pos
    have hn := Nat.mod_lt N pos
    unfold lift
    rw [Nat.add_mod N (offset e) D, Nat.mod_eq_of_lt (off_lt e)]
    unfold offset
    split
    · rename_i le
      rw [show N%D+(e%D-N%D)=e%D by omega, Nat.mod_mod]
    · rename_i lt
      rw [show N%D+(D-(N%D-e%D))=e%D+D by omega, Nat.add_mod_right, Nat.mod_mod]
  have witness (j : Fin (3^w)) :
      ∃ s, (g j).1≤s ∧ s≤lift (endpoint j) ∧ s%D=(g j).1%D ∧
        DiagonalProjection.diagBit a (lift (endpoint j)) s=1 := by
    have near := (good j).2.2.2
    change absDiff (r+i) (endpoint j)≤D-1 at near
    unfold absDiff at near
    have before : endpoint j≤N := by omega
    have bit : DiagonalProjection.diagBit a (endpoint j) (g j).1=1 := by
      unfold DiagonalProjection.diagBit
      rw [bitRow_exact,show endpoint j-(g j).1=(g j).2 by dsimp [endpoint]; omega]
      exact (good j).1
    exact DiagonalProjection.diagonal_project a w (endpoint j) (lift (endpoint j)) (g j).1
      (by dsimp [endpoint]; omega)
      (Nat.le_trans before (lift_bounds _).1) (lift_phase _).symm bit
  let s (j : Fin (3^w)) := Classical.choose (witness j)
  have sg (j : Fin (3^w)) := Classical.choose_spec (witness j)
  let f (j : Fin (3^w)) := (s j,lift (endpoint j))
  refine ⟨f,?_,?_⟩
  · intro j k eq
    have depth := congrArg Prod.fst eq
    have ends := congrArg Prod.snd eq
    change s j=s k at depth
    change lift (endpoint j)=lift (endpoint k) at ends
    apply inj
    apply Prod.ext
    · change (g j).1%D=(g k).1%D
      calc
        (g j).1%D = s j%D := (sg j).2.2.1.symm
        _ = s k%D := congrArg (fun x => x%D) depth
        _ = (g k).1%D := (sg k).2.2.1
    · change endpoint j%D=endpoint k%D
      rw [← lift_phase (endpoint j), ← lift_phase (endpoint k), ends]
  · intro j
    have near := (good j).2.1
    unfold absDiff at near
    have bound : r-(D-1)≤s j :=
      Nat.le_trans (show r-(D-1)≤(g j).1 by omega) (sg j).1
    have bit := (sg j).2.2.2
    unfold DiagonalProjection.diagBit at bit
    rw [bitRow_exact] at bit
    exact ⟨bound,(sg j).2.1,(lift_bounds _).1,(lift_bounds _).2,bit⟩

end Conjecture.HexParity
