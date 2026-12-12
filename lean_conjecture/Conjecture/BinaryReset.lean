import Conjecture.HybridErasure

namespace Conjecture.HybridErasure

private theorem odd_left_of_odd_right (a : Nat → Nat) (i : Nat)
    (odd : ∀ R, ∃ s, R≤s ∧ d a s (i+1)%2=1) :
    ∀ R, ∃ s, R≤s ∧ d a s i%2=1 := by
  intro R
  obtain ⟨s,hs,b⟩ := odd R
  by_cases o : d a s i%2=1
  · exact ⟨s,hs,o⟩
  · refine ⟨s+1,by omega,?_⟩
    change absDiff (d a s i) (d a s (i+1))%2=1
    rw [absDiff_bit,b]
    omega

private theorem binary_tail_of_small (a : Nat → Nat) (J : Nat)
    (tail : ∀ i, J≤i → 1≤a i ∧ a i≤2) :
    ∀ t i, 0<t → J≤i → d a t i≤1 := by
  intro t i ht hi
  have first (j : Nat) (hj : J≤j) : d a 1 j≤1 := by
    have u := tail j hj
    have v := tail (j+1) (by omega)
    change absDiff (a j) (a (j+1))≤1
    unfold absDiff
    omega
  rw [show t=1+(t-1) by omega,d_restart]
  exact binary_cone (d a 1) (t-1) i (fun j hj _ => first j (by omega))

/-- A small-tail seed settles into binary rows and keeps producing odd roots. -/
private theorem settling_seed (a : Nat → Nat) (J : Nat) :
    ∃ q : Nat → Nat, (∀ i, i<J → q i=a i) ∧
      (∀ i, J≤i → 1≤q i ∧ q i≤2) ∧
      (∃ T, 0<T ∧ ∀ s i, T≤s → d q s i≤1) ∧
      (∀ R, ∃ s, R≤s ∧ d q s 0%2=1) := by
  let q := fun i => if i<J then a i else if i=J then 1 else 2
  have qtail (i : Nat) (hi : J≤i) : 1≤q i ∧ q i≤2 := by
    by_cases eq : i=J <;> simp [q,show ¬ i<J by omega,eq]
  have far (s i : Nat) (hs : 0<s) (hi : J<i) : d q s i=0 := by
    have first (j : Nat) (hj : J<j) : d q 1 j=0 := by
      change absDiff (q j) (q (j+1))=0
      simp [q,show ¬ j<J by omega,show j≠J by omega,
        show ¬ j+1<J by omega,show j+1≠J by omega,absDiff]
    have later (u j : Nat) (hj : J<j) : d q (1+u) j=0 := by
      induction u generalizing j with
      | zero => exact first j hj
      | succ u ih =>
        change absDiff (d q (1+u) j) (d q (1+u) (j+1))=0
        rw [ih j hj,ih (j+1) (by omega)]
        rfl
    simpa only [show 1+(s-1)=s by omega] using later (s-1) i hi
  have marker (s : Nat) : d q s J=1 := by
    induction s with
    | zero => simp [d,q]
    | succ s ih =>
      change absDiff (d q s J) (d q s (J+1))=1
      rw [ih]
      cases s with
      | zero => simp [d,q,show ¬ J+1<J by omega,absDiff]
      | succ s => rw [far (s+1) (J+1) (by omega) (by omega)]; decide
  have settle (k : Nat) (hk : k≤J) : ∃ T, 0<T ∧
      (∀ s i, T≤s → J-k≤i → d q s i≤1) ∧
      (∀ R, ∃ s, R≤s ∧ d q s (J-k)%2=1) := by
    induction k with
    | zero =>
      refine ⟨1,by decide,?_,?_⟩
      · intro s i hs hi
        exact binary_tail_of_small q J qtail s i (by omega) (by omega)
      · intro R
        exact ⟨R,by omega,by rw [Nat.sub_zero,marker]⟩
    | succ k ih =>
      obtain ⟨T,hT,good,odd⟩ := ih (by omega)
      let i := J-(k+1)
      have eq : i+1=J-k := by dsimp [i]; omega
      have adjacent : ∀ R, ∃ s, R≤s ∧ d q s (i+1)%2=1 := by simpa only [eq] using odd
      obtain ⟨U,hu,stable⟩ := settle_from_neighbor q i T
        (fun s hs => good s (i+1) hs (by omega)) adjacent
      refine ⟨U,by omega,?_,odd_left_of_odd_right q i adjacent⟩
      intro s j hs hj
      by_cases e : j=i
      · rw [e]; exact stable s hs
      · exact good s j (by omega) (by dsimp [i] at e; omega)
  obtain ⟨T,hT,good,odd⟩ := settle J (by omega)
  exact ⟨q,fun i hi => by simp [q,hi],qtail,
    ⟨T,hT,fun s i hs => good s i hs (by omega)⟩,by simpa only [Nat.sub_self] using odd⟩

/-- Every finite raw prefix can be extended with positive half-gaps in
{1,2} so that an entire subsequent row is zero. The extension is
constructed only from the prefix and a finite settling time. -/
theorem periodic_binary_reset (a : Nat → Nat) (J : Nat) :
    ∃ b : Nat → Nat, (∀ i, i<J → b i=a i) ∧
      (∀ i, J≤i → 1≤b i ∧ b i≤2) ∧
      ∃ m, (∀ i, 2^m≤i → b (i+2^m)=b i) ∧ ∀ i, d b (2^m) i=0 := by
  obtain ⟨q,qprefix,qtail,⟨T,hT,good⟩,_⟩ := settling_seed a J
  let m := J+T+1
  let P := 2^m
  have past : J+T<P := by
    have z : m<2^m := Nat.lt_two_pow_self
    dsimp [P,m] at *
    omega
  let b := fun i => if i<P then q i else if q (i%P)%2=1 then 1 else 2
  have hpref : ∀ i, i<J → b i=a i := by
    intro i hi
    simpa [b,show i<P by omega] using qprefix i hi
  have tail : ∀ i, J≤i → 1≤b i ∧ b i≤2 := by
    intro i hi
    by_cases hp : i<P
    · simpa [b,hp] using qtail i hi
    · by_cases e : q (i%P)%2=1 <;> simp [b,hp,e]
  have frozen (i : Nat) (hi : i<J) : d b T i=d q T i := by
    apply fixed_cone_value
    intro j _ hj
    simp [b,show j<P by omega]
  have binary (i : Nat) : d b T i≤1 := by
    by_cases hi : i<J
    · rw [frozen i hi]
      exact good T i (by omega)
    · exact binary_tail_of_small b J tail T i hT (by omega)
  have residue (i : Nat) : b i%2=q (i%P)%2 := by
    by_cases hp : i<P
    · simp [b,hp,Nat.mod_eq_of_lt hp]
    · by_cases e : q (i%P)%2=1
      · simp [b,hp,e]
      · have zero : q (i%P)%2=0 := by omega
        simp [b,hp,zero]
  refine ⟨b,hpref,tail,m,?_,?_⟩
  · intro i hi
    change P≤i at hi
    change b (i+P)=b i
    simp only [b,show ¬ i<P by omega,show ¬ i+P<P by omega,ite_false]
    rw [Nat.add_mod]
    simp
  intro i
  change d b P i=0
  have ev : d b P i%2=0 := by
    have eq : b (i+P)%2=b i%2 := by
      rw [residue,residue,Nat.add_mod]
      simp
    have jump := frobenius_jump b m 0 i
    simp only [Nat.zero_add,d] at jump
    change d b P i%2=(b i%2+b (i+P)%2)%2 at jump
    rw [eq] at jump
    omega
  have bounded : d b P i≤1 := by
    rw [show P=T+(P-T) by omega,d_restart]
    exact binary_cone (d b T) (P-T) i (fun j _ _ => binary j)
  omega

end Conjecture.HybridErasure
