import Conjecture.Extremal
import Conjecture.Obstructions

namespace Conjecture.BoundedLifts

private def marker (i : Nat) : Prop := ∃ k : Nat, i = 2^k

private noncomputable def digit (p : Nat → Nat) (i : Nat) : Nat := by
  classical
  exact if marker i then 1 + p i % 2 else 3 * (1 - p i % 2)

/-- For positive depths, adding a constant to every seed leaves the differences unchanged. -/
private theorem shift_constant (a : Nat → Nat) (C s i : Nat) :
    d (fun j => C+a j) (s+1) i = d a (s+1) i := by
  induction s generalizing i with
  | zero => change absDiff (C+a i) (C+a (i+1)) = absDiff (a i) (a (i+1)); unfold absDiff; omega
  | succ s ih =>
    change absDiff (d _ (s+1) i) (d _ (s+1) (i+1)) = absDiff (d a (s+1) i) (d a (s+1) (i+1))
    rw [ih i, ih (i+1)]

private theorem extreme_segment (a : Nat → Nat) (s i : Nat)
    (ends : ∀ j, i ≤ j → j ≤ i+s → a j = 0 ∨ a j = 3) :
    d a s i = 0 ∨ d a s i = 3 := by
  have eqn := extremal_pascal_value a s i 3 ends
  have lt := Nat.mod_lt (weightedWindow (pascalWeights s) (topIndicator 3 a) i) (by decide : 0<2)
  omega

private theorem marker_survives (a : Nat → Nat) (s i : Nat)
    (ends : ∀ j, i ≤ j → j < i+s → a j = 0 ∨ a j = 3)
    (last : a (i+s) = 1 ∨ a (i+s) = 2) :
    d a s i = 1 ∨ d a s i = 2 := by
  induction s generalizing i with
  | zero => exact last
  | succ s ih =>
    have left := extreme_segment a s i (fun j lo hi => ends j lo (by omega))
    have right := ih (i+1) (fun j lo hi => ends j (by omega) (by omega))
      (by rwa [show i+1+s = i+(s+1) by omega])
    change absDiff _ _ = 1 ∨ absDiff _ _ = 2
    unfold absDiff
    omega

private theorem root_cap (a : Nat → Nat) (T W H : Nat)
    (safe : ∀ k ≤ W, d a (T+k) 0 ≤ H) (c t : Nat) (fit : c+t ≤ W) :
    d a (T+t) c ≤ H * 2^c := by
  induction c generalizing t with
  | zero => simpa using safe t (by omega)
  | succ c ih =>
    have h0 := ih t (by omega)
    have h1 := ih (t+1) (by omega)
    change absDiff (d a (T+t) c) (d a (T+t) (c+1)) ≤ H * 2^c at h1
    unfold absDiff at h1
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    omega

private theorem zeros_right (a : Nat → Nat) (T c W : Nat)
    (zero : ∀ t ≤ W, d a (T+t) c = 0) (j t : Nat) (fit : j+t ≤ W) :
    d a (T+t) (c+j) = 0 := by
  induction j generalizing t with
  | zero => exact zero t (by omega)
  | succ j ih =>
    have h0 := ih t (by omega)
    have h1 := ih (t+1) (by omega)
    change absDiff (d a (T+t) (c+j)) (d a (T+t) (c+j+1)) = 0 at h1
    simpa [h0,absDiff,Nat.add_assoc] using h1

/-- Preserve any positive prefix and every subsequent parity. The tail stays close to prescribed dyadic levels and causes a half-apex exceeding the prescribed height in each specified interval of depths. -/
theorem recurrent_parity_lift (p : Nat → Nat) (positive : ∀ i, 0 < p i) (J H : Nat) (level : Nat → Nat) :
    ∃ g : Nat → Nat, (∀ i < J, g i = p i) ∧ (∀ i, 0 < g i ∧ g i % 2 = p i % 2) ∧
      (∀ i, J ≤ i → absDiff (g i) (level (i-1).log2) ≤ 4*(H*2^J+2)) ∧
      ∀ T, 1 ≤ T → ∃ s, T ≤ s ∧ s ≤ 4*max T J ∧ H < d g s 0 := by
  classical
  let q := 2*((H*2^J+1)/2)+1
  let base := fun k => 2*(level k / (2*q))
  let v := fun i => base (i-1).log2 + (1 + digit p i)
  let g := fun i => if i<J then p i else q * v i
  have qpos : 0 < q := by exact Nat.zero_lt_succ _
  have odd : q%2=1 := by simp [q, Nat.add_mod]
  have spec (i : Nat) : 0 < 1+digit p i ∧ 1+digit p i ≤ 4 ∧ v i%2 = p i%2 := by
    dsimp [v,base,digit]
    split <;> omega
  have tail (i : Nat) (hi : J ≤ i) : g i = q*v i := by simp [g,show ¬i<J by omega]
  have scale (s i : Nat) (hi : J ≤ i) : d g s i = q * d v s i :=
    scaled_cone g v s i q (fun j lo _ => tail j (by omega))
  refine ⟨g,fun i hi => ite_eq_left hi,?_,?_,?_⟩
  · intro i
    by_cases hi : i<J
    · simpa [g,hi] using positive i
    · rw [tail i (by omega)]
      exact ⟨Nat.mul_pos qpos (by dsimp [v]; omega), by rw [Nat.mul_mod,odd, Nat.one_mul, Nat.mod_mod,(spec i).2.2]⟩
  · intro i hi
    let x := level (i-1).log2
    have residual := Nat.mod_add_div x (2*q)
    have remLt := Nat.mod_lt x (show 0 < 2*q by omega)
    have ceiling := Nat.mul_le_mul_left q (spec i).2.1
    have normal : g i = (2*q)*(x/(2*q)) + q*(1+digit p i) := by
      rw [tail i hi]
      dsimp [v,base,x]
      rw [Nat.mul_add,← Nat.mul_assoc,q.mul_comm 2]
    have size : q ≤ H*2^J+2 := by dsimp [q]; omega
    change absDiff (g i) x ≤ _
    rw [normal]
    unfold absDiff
    omega
  · intro T Tpos
    let N := max T J
    have TN : T ≤ N := Nat.le_max_left ..
    have JN : J ≤ N := Nat.le_max_right ..
    let k := N.log2+1
    let B := 2^k
    let j := 2*B-T
    have positiveN : N ≠ 0 := by omega
    have big : N < B := Nat.lt_log2_self
    have small : B ≤ 2*N := by
      have := Nat.log2_self_le positiveN
      dsimp [B,k]
      rw [Nat.pow_succ]
      omega
    have width : j+T = 2*B := by dsimp [j]; omega
    have after : J ≤ j := by omega
    have endmark : marker (j+T) :=
      ⟨k+1,by rw [width,Nat.pow_succ,Nat.mul_comm]⟩
    have ordinary (i : Nat) (lo : j ≤ i) (hi : i < j+T) : ¬marker i := by
      rintro ⟨u,rfl⟩
      by_cases h : u ≤ k
      · have le : 2^u ≤ B := Nat.pow_le_pow_right Nat.zero_lt_two h
        omega
      · have ge := Nat.pow_le_pow_right Nat.zero_lt_two (show k+1 ≤ u by omega)
        rw [Nat.pow_succ] at ge
        omega
    have live := marker_survives (digit p) T j (by
      intro i lo hi
      simp only [digit, ite_eq_right (ordinary i lo hi)]
      omega) (by
      simp only [digit,ite_eq_left endmark]
      omega)
    have nonzero : d g T j ≠ 0 := by
      rw [scale T j after]
      obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
      have constant : d v T j = d (fun i => (base k+1) + digit p i) T j := by
        apply Obstruction.triangle_congr
        intro i lo hi
        have band : (i-1).log2 = k := by
          apply (Nat.log2_eq_iff (by omega : i-1 ≠ 0)).mpr
          change B ≤ i-1 ∧ i-1 < 2^(k+1)
          rw [Nat.pow_succ]
          change B ≤ i-1 ∧ i-1 < B*2
          omega
        simp only [v,band,Nat.add_assoc]
      rw [constant,hr,shift_constant]
      rw [hr] at live
      have positiveCell : 0 < d (digit p) (r+1) j := by rcases live with h|h <;> rw [h] <;> decide
      exact Nat.ne_of_gt (Nat.mul_pos qpos positiveCell)
    apply Classical.byContradiction
    intro no
    have safe (t : Nat) (ht : t ≤ j) : d g (T+t) 0 ≤ H := by
      apply Nat.le_of_not_gt
      intro fail
      apply no
      exact ⟨T+t,by omega,by change T+t ≤ 4*N; omega,fail⟩
    have zeros (u : Nat) (fit : u ≤ j-J) : d g (T+u) J = 0 := by
      have cap := root_cap g T j H safe J u (by omega)
      rw [scale _ _ (Nat.le_refl J)] at cap ⊢
      have large : H*2^J < q := by dsimp [q]; omega
      by_cases hz : d v (T+u) J = 0
      · simp [hz]
      · have := Nat.mul_le_mul_left q (show 1 ≤ d v (T+u) J by omega)
        simp only [Nat.mul_one] at this
        omega
    have same := zeros_right g T J (j-J) zeros (j-J) 0 (by omega)
    exact nonzero (by simpa [Nat.add_sub_cancel' after] using same)

/-- An extension of any given prime prefix tracks prescribed gap levels
and agrees at every prime index modulo four. It has full apices of size at least three at arbitrarily
large depths, with a bound on the interval to the next such apex. -/
theorem recurrent_prime_color_countermodel (J : Nat) (level : Nat → Nat) :
    ∃ a : Nat → Nat, (∀ i ≤ J+1, a i = nthPrime i) ∧
      (∀ i, a i % 4 = nthPrime i % 4) ∧ (∀ i, a i < a (i+1)) ∧
      (∀ i, J ≤ i → absDiff (a (i+2) - a (i+1)) (2*level (i-1).log2) ≤ 8*(2*2^J+2)) ∧
      ∀ T, 1 ≤ T → ∃ k, T+1 ≤ k ∧ k ≤ 4*max T J+2 ∧ 3 ≤ d a k 0 := by
  have primeStep (i : Nat) : nthPrime (i+2) = nthPrime (i+1) + 2*h1 i := by
    have inc : nthPrime (i+1) < nthPrime (i+2) := nthPrime_lt_succ (i+1)
    have val := prime_tail_half 0 i
    change absDiff (nthPrime (i+1)) (nthPrime (i+2)) = 2*h1 i at val
    unfold absDiff at val
    omega
  have pos (i : Nat) : 0 < h1 i := by
    have := primeStep i
    have inc : nthPrime (i+1) < nthPrime (i+2) := nthPrime_lt_succ (i+1)
    omega
  obtain ⟨g,pre,par,cap,large⟩ := recurrent_parity_lift h1 pos J 2 level
  let a := Obstruction.liftGap g
  have step (i : Nat) : a (i+2) = a (i+1) + 2*g i := rfl
  refine ⟨a,?_,?_,?_,?_,?_⟩
  · intro i
    cases i with
    | zero => intro _; exact nthPrime_zero.symm
    | succ i =>
      induction i with
      | zero => intro _; exact nthPrime_one.symm
      | succ i ih =>
        intro fit
        rw [step,primeStep, ih (by omega),pre i (by omega)]
  · intro i
    cases i with
    | zero => rw [nthPrime_zero]; rfl
    | succ i =>
      induction i with
      | zero => rw [nthPrime_one]; rfl
      | succ i ih =>
        rw [step,primeStep]
        have := (par i).2
        omega
  · intro i
    cases i with
    | zero => change 2 < 3; decide
    | succ i => rw [step]; have := (par i).1; omega
  · intro i hi
    rw [step,Nat.add_sub_cancel_left,absDiff_double]
    have := cap i hi
    omega
  · intro T hT
    obtain ⟨s,lo,hi,hit⟩ := large T hT
    by_cases bad : 3 ≤ d a (s+1) 0
    · exact ⟨s+1,by omega,by omega,bad⟩
    · refine ⟨s+2,by omega,by omega,?_⟩
      change 3 ≤ d (Obstruction.liftGap g) (s+2) 0
      rw [Obstruction.liftGap_left_step]
      change ¬3 ≤ d (Obstruction.liftGap g) (s+1) 0 at bad
      unfold absDiff
      omega

end Conjecture.BoundedLifts
