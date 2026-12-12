import Conjecture.PrimeExitWave
import Conjecture.HybridErasure
import Conjecture.Extremal

namespace Conjecture.HybridErasure

/-- A zero row of a positive binary tail can be perturbed far after a prescribed
prefix by positive seeds at most four, forcing an arbitrarily late apex two. -/
theorem finite_cap_four_pulse (b : Nat → Nat) (J R T : Nat) (hR : 0<R)
    (hzero : ∀ i,d b R i=0) (htail : ∀ i,J≤i → 1≤b i ∧ b i≤2) :
    ∃ f : Nat → Nat, (∀ i,i<J → f i=b i) ∧ (∀ i,J≤i → 1≤f i ∧ f i≤4) ∧
      (∃ K, (∀ i, K≤i → f i=b i) ∧ (∀ i, K≤i → d f R i=0)) ∧
      (∀ i, d f R i=0 ∨ d f R i=2) ∧ ∃ s,T≤s ∧ d f (R+s) 0=2 := by
  let w := J+R+T
  let f := fun i => if w ≤ i ∧ i < w+R then (if b i % 2 = 0 then 4 else 1) else
    if i = w+R then (if b i % 2 = 0 then 2 else 3) else b i
  have preEq : ∀ i, i<w → f i=b i := by
    intro i hi
    simp [f, show ¬(w≤i ∧ i<w+R) by omega, show i≠w+R by omega]
  have body : ∀ i, w≤i → i<w+R → f i=1 ∨ f i=4 := by
    intro i hlo hhi
    have hit : w≤i ∧ i<w+R := ⟨hlo,hhi⟩
    simp only [f, ite_eq_left hit]
    split <;> simp
  have endpoint : f (w+R)=2 ∨ f (w+R)=3 := by
    simp only [f, Nat.lt_irrefl, and_false, ite_false, ite_true]
    split <;> simp
  have parity : ∀ i, f i%2=b i%2 := by
    intro i
    by_cases he : w≤i ∧ i<w+R
    · by_cases hp : b i%2=0 <;> simp [f,he,hp] <;> omega
    · by_cases heq : i=w+R
      · simp only [f, ite_eq_right he, ite_eq_left heq]
        split <;> omega
      · simp only [f, ite_eq_right he, ite_eq_right heq]
  have cap : ∀ i, J≤i → 1≤f i ∧ f i≤4 := by
    intro i hi
    have hb := htail i hi
    by_cases he : w≤i ∧ i<w+R
    · by_cases hp : b i%2=0 <;> simp [f,he,hp] <;> omega
    · by_cases heq : i=w+R
      · simp only [f, ite_eq_right he, ite_eq_left heq]
        split <;> omega
      · simp only [f, ite_eq_right he, ite_eq_right heq]; omega
  have even : ∀ i, d f R i%2=0 := by
    intro i
    rw [parity_persistence f b parity, hzero i]
  have stepRun (i : Nat) (hi : i<R-1) : 3 ∣ d f 1 (w+i) := by
    have a := body (w+i) (by omega) (by omega)
    have b' := body (w+i+1) (by omega) (by omega)
    change 3 ∣ absDiff (f (w+i)) (f (w+i+1))
    rcases a with a | a <;> rcases b' with b' | b' <;> rw [a,b'] <;> decide
  have exit : d f 1 (w+(R-1))=1 ∨ d f 1 (w+(R-1))=2 := by
    have a := body (w+(R-1)) (by omega) (by omega)
    change absDiff (f (w+(R-1))) (f (w+(R-1)+1))=1 ∨
      absDiff (f (w+(R-1))) (f (w+(R-1)+1))=2
    rw [show w+(R-1)+1=w+R by omega]
    rcases a with a | a <;> rcases endpoint with e | e <;> rw [a,e] <;> decide
  have nonzero : d f R w ≠ 0 := by
    have wave := PrimeExitWave.right_exit_wave (d f 1) 3 w (R-1) stepRun (R-1) (by omega)
    rw [show w+(R-1)-(R-1)=w by omega, ← d_restart, show 1+(R-1)=R by omega] at wave
    intro zero
    rw [zero] at wave
    unfold PrimeExitWave.SignedResidue at wave
    rcases exit with e | e <;> rw [e] at wave <;> rcases wave with ⟨k,hk⟩ | ⟨k,hk⟩ <;> omega
  obtain ⟨c, hc, hmin⟩ := least_nat_witness (P := fun i => d f R i ≠ 0) ⟨w,nonzero⟩
  have cw : c≤w := hmin w nonzero
  have earlier : ∀ i, i<c → d f R i=0 := by
    intro i hi
    by_cases he : d f R i=0
    · exact he
    · have := hmin i he
      omega
  have near : w-R≤c := by
    apply Nat.le_of_not_gt
    intro h
    have eq : d f R c=d b R c := fixed_cone_value R c (fun j _ hj => preEq j (by omega))
    exact hc (eq.trans (hzero c))
  have allCap (c : Nat) (near : w-R≤c) : d f R c ≤ 3 := by
    rw [show R=1+(R-1) by omega, d_restart]
    apply cone_cap
    intro j hlo hhi
    have a := cap j (by omega)
    have b' := cap (j+1) (by omega)
    change absDiff (f j) (f (j+1))≤3
    unfold absDiff
    omega
  have two : d f R c=2 := by
    have e := even c
    have m := allCap c near
    omega
  have postEq : ∀ i, w+R+1≤i → f i=b i := by
    intro i hi
    simp [f, show ¬(w≤i ∧ i<w+R) by omega, show i≠w+R by omega]
  have postZero : ∀ i, w+R+1≤i → d f R i=0 := by
    intro i hi
    have eq : d f R i=d b R i := fixed_cone_value R i (fun j hj _ => postEq j (by omega))
    exact eq.trans (hzero i)
  have binaryTwo : ∀ i, d f R i=0 ∨ d f R i=2 := by
    intro i
    by_cases h : w-R≤i
    · have m := allCap i h
      have e := even i
      omega
    · left
      have eq : d f R i=d b R i := fixed_cone_value R i (fun j _ hj => preEq j (by omega))
      exact eq.trans (hzero i)
  refine ⟨f, fun i hi => preEq i (by omega), cap, ⟨w+R+1,postEq,postZero⟩, binaryTwo, c, by omega, ?_⟩
  rw [d_restart]
  cases c with
  | zero => exact two
  | succ c =>
    rw [Obstruction.constant_prefix_edge c 0 0 (fun k _ hk => earlier k (by omega))]
    simpa only [Nat.zero_add, absDiff, Nat.zero_sub, Nat.sub_zero] using two

end Conjecture.HybridErasure
