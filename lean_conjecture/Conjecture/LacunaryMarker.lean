import Conjecture.Extremal

namespace Conjecture.LacunaryMarker

/-- With dyadic sites chosen in increasing order, every difference has the
left endpoint's exact power of two after removing the common scale. -/
theorem dyadic_gap_marker {a e : Nat → Nat} {t n r k : Nat} (pos : 0<t)
    (inc : ∀ j, j≤r → e j<e (j+1)) (width : ∀ j, j≤r+1 → e j<k)
    (gaps : ∀ j, j≤r → a (n+j)=t*(2^e (j+1)-2^e j)) :
    (∃ u, d a r n = t*2^e 0*(2*u+1)) ∧ 0<d a r n ∧ d a r n<t*2^k := by
  have ratio (j : Nat) (hj : j≤r) :
      ∃ z, 0<z ∧ 2^e (j+1) = 2^e j * (2*z) := by
    have less := inc j hj
    let k' := e (j+1)-(e j+1)
    have power : e (j+1)=e j+(k'+1) := by dsimp [k']; omega
    refine ⟨2^k',Nat.pow_pos (by decide),?_⟩
    rw [power,Nat.pow_add,Nat.pow_succ,Nat.mul_comm (2^k') 2]
  have odd (s j : Nat) (hj : j+s≤r) :
      ∃ u, d a s (n+j)=t*2^e j*(2*u+1) := by
    induction s generalizing j with
    | zero =>
      obtain ⟨z,hz,powers⟩ := ratio j (by omega)
      refine ⟨z-1,?_⟩
      change a (n+j)=_
      rw [gaps j (by omega), powers,Nat.mul_assoc]
      congr 1
      have same : 2*(z-1)+1=2*z-1 := by omega
      rw [same,Nat.mul_sub,Nat.mul_one]
    | succ s ih =>
      obtain ⟨u,hu⟩ := ih j (by omega)
      obtain ⟨v,hv⟩ := ih (j+1) (by omega)
      obtain ⟨z,_,powers⟩ := ratio j (by omega)
      let B := z*(2*v+1)
      have rescale : t*2^e (j+1)*(2*v+1)=(t*2^e j)*(2*B) := by
        rw [powers]
        dsimp [B]
        ac_rfl
      let delta := absDiff (2*u+1) (2*B)
      have delta_odd : delta=2*(delta/2)+1 := by dsimp [delta,absDiff]; omega
      refine ⟨delta/2,?_⟩
      change absDiff (d a s (n+j)) (d a s (n+j+1))=_
      rw [show n+j+1=n+(j+1) by omega,hu,hv,rescale,←delta_odd]
      simp only [delta,absDiff,Nat.mul_add,Nat.mul_sub]
  obtain ⟨u,apex⟩ := odd r 0 (by omega)
  simp only [Nat.add_zero] at apex
  refine ⟨⟨u,apex⟩,apex ▸ Nat.mul_pos (Nat.mul_pos pos (Nat.pow_pos (by decide))) (by omega),?_⟩
  have bounded := cone_cap a r n (t*2^k-1) (by
    intro i lo hi
    have gap := gaps (i-n) (by omega)
    rw [show n+(i-n)=i by omega] at gap
    have le := Nat.mul_le_mul_left t (Nat.sub_le (2^e (i-n+1)) (2^e (i-n)))
    have lt := Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_right (by decide : 1<2) (width (i-n+1) (by omega))) pos
    omega)
  have := Nat.mul_pos pos (Nat.pow_pos (n:=k) (by decide : 0<2))
  omega

/-- A cluster of consecutive canonical primes drawn from one translated finite
dyadic tuple supplies a positive marker uniformly bounded in terms of the tuple. -/
theorem canonical_dyadic_marker {t b n r k : Nat} (pos : 0<t) (e : Nat → Nat)
    (width : ∀ j, j≤r+1 → e j<k)
    (sites : ∀ j, j≤r+1 → nthPrime (n+1+j)=b+2*t*2^e j) :
    (∃ u, h r n = t*2^e 0*(2*u+1)) ∧ 0<h r n ∧ h r n<t*2^k := by
  refine dyadic_gap_marker (e:=e) pos ?_ width ?_
  · intro j hj
    apply Nat.lt_of_not_ge
    intro rev
    have smaller := Nat.mul_le_mul_left (2*t) (Nat.pow_le_pow_right (by decide : 0<2) rev)
    have increasing := nthPrime_lt_succ (n+1+j)
    rw [sites j (by omega),show n+1+j+1=n+1+(j+1) by omega,sites (j+1) (by omega)] at increasing
    omega
  · intro j hj
    unfold h1
    rw [show n+j+2=n+1+(j+1) by omega, show n+j+1=n+1+j by omega,
      sites (j+1) (by omega),sites j (by omega),Nat.add_sub_add_left,← Nat.mul_sub,
      Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0<2)]

/-- One consecutive prime cluster yields a whole adjacent string of distinct
positive markers. Each marker retains the exact dyadic factor of its first site. -/
theorem adjacent_dyadic_markers {t base n r b k : Nat} (pos : 0<t) (e : Nat → Nat)
    (width : ∀ j, j≤r+b+1 → e j<k)
    (sites : ∀ j, j≤r+b+1 → nthPrime (n+1+j)=base+2*t*2^e j) :
    (∀ i, i≤b → (∃ u, h r (n+i)=t*2^e i*(2*u+1)) ∧
      0<h r (n+i) ∧ h r (n+i)<t*2^k) ∧
    (∀ i j, i≤b → j≤b → (h r (n+i)=h r (n+j) ↔ i=j)) := by
  have markers (i : Nat) (hi : i≤b) :
      (∃ u, h r (n+i)=t*2^e i*(2*u+1)) ∧ 0<h r (n+i) ∧ h r (n+i)<t*2^k := by
    apply canonical_dyadic_marker pos (fun z => e (i+z))
      (fun z hz => width (i+z) (by omega))
    intro z hz
    rw [show n+i+1+z=n+1+(i+z) by omega]
    exact sites (i+z) (by omega)
  have separate (i j : Nat) (lt : i<j) (bound : j≤b) : h r (n+i)≠h r (n+j) := by
    have ordered : e i<e j := by
      apply Nat.lt_of_not_ge
      intro rev
      have a := Nat.mul_le_mul_left (2*t) (Nat.pow_le_pow_right (by decide : 0<2) rev)
      have z : nthPrime (n+1+i)<nthPrime (n+1+j) := nthPrime_strict (by omega)
      rw [sites i (by omega),sites j (by omega)] at z
      omega
    obtain ⟨u,hu⟩ := (markers i (by omega)).1
    obtain ⟨v,hv⟩ := (markers j bound).1
    let z := e j - (e i+1)
    let w := 2^z*(2*v+1)
    have power : 2^e j=2^e i*(2^z*2) := by
      rw [show e j=e i+(z+1) by dsimp [z]; omega,Nat.pow_add,Nat.pow_succ]
    have right : h r (n+j)=(t*2^e i)*(2*w) := by
      rw [hv,power]
      dsimp [w]
      ac_rfl
    intro same
    have cancelled := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos pos (Nat.pow_pos (by decide : 0<2)))
      (hu.symm.trans (same.trans right))
    omega
  refine ⟨markers,?_⟩
  intro i j hi hj
  constructor
  · intro same
    by_cases eq : i=j
    · exact eq
    by_cases lt : i<j
    · exact False.elim (separate i j lt hj same)
    · exact False.elim (separate j i (by omega) hi same.symm)
  · rintro rfl
    rfl

end Conjecture.LacunaryMarker

