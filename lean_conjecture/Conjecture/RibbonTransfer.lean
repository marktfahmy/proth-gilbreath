import Conjecture.PathEnergy
import Conjecture.BoundaryDensity

namespace Conjecture.RibbonTransfer

open PathEnergy RootLyapunov BoundaryDensity

/-- Reading one parity from each row of a triangle in any fixed
column schedule is injective on the boundary word. -/
theorem parity_recovery (a b f : Nat → Nat) (A S : Nat)
    (fit : ∀ t, A ≤ t → t ≤ S → t + f t ≤ S)
    (same : ∀ t, A ≤ t → t ≤ S → d a t (f t) % 2 = d b t (f t) % 2) :
    ∀ t i, A ≤ t → t+i ≤ S → d a t i % 2 = d b t i % 2 := by
  intro t i ha hs
  induction left : S-t using Nat.strongRecOn generalizing t i with
  | ind l ih =>
    let P := fun j => d a t j % 2 = d b t j % 2
    have link (j : Nat) (hj : t+j < S) : P j ↔ P (j+1) := by
      have h := ih (S-(t+1)) (by omega) (t+1) j (by omega) (by omega) rfl
      rw [d, d, absDiff_bit, absDiff_bit] at h
      unfold P
      omega
    have flat (j : Nat) (hj : t+j ≤ S) : P 0 ↔ P j := by
      induction j with
      | zero => rfl
      | succ j h => exact (h (by omega)).trans (link j (by omega))
    exact (flat i hs).mp ((flat (f t) (fit t ha (by omega))).mpr (same t ha (by omega)))

/-- The side length is L+1. Each test is at fixed width before taking
the limit in the number of time translates. -/
def box (L A : Nat) := energy h1 2 A (L+1) (L+1)

/-- This event uses only the parity triangle and the three parameters. -/
def Cheap (D L H A : Nat) : Prop :=
  ∃ m w, Ribbon h1 D A (A+L) 0 m w ∧
    sumRange (fun q => (q-2)^2) 2 m ≤ H ∧ w^2 ≤ 6*D*H

noncomputable def rare (D L H A : Nat) : Nat := by
  classical
  exact if Cheap D L H A then 1 else 0

/-- Two estimates over the same translates, with no assumption on
individual prime gaps or on the largest entry of any deep row. -/
def MeanTest : Prop :=
  ∀ B : Nat, ∃ D L H K : Nat, 1 ≤ D ∧ ∀ n, K ≤ n →
    B * sumRange (rare D L H) 0 n ≤ n ∧
    B * sumRange (box L) 0 n ≤ (H+1)*n

private def large (s : Nat) := if 2 ≤ h s 0 then 1 else 0

private theorem shift (f : Nat → Nat) (A n : Nat) :
    sumRange f A n = sumRange (fun t => f (A+t)) 0 n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumRange, ih, Nat.zero_add]

private theorem cat (f : Nat → Nat) (A n k : Nat) :
    sumRange f A (n+k) = sumRange f A n + sumRange f (A+n) k := by
  induction k with
  | zero => simp [sumRange]
  | succ k ih =>
    rw [Nat.add_succ, sumRange, ih]; conv => rhs; rhs; rw [sumRange]
    rw [Nat.add_assoc A, Nat.add_assoc]

private theorem monotone (f : Nat → Nat) (A r t : Nat) (h : r ≤ t) :
    sumRange f A r ≤ sumRange f A t := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [cat]; omega

private theorem captured (D L H A : Nat) (hd : 1 ≤ D) (hz : 2 ≤ h (A+L) 0)
    (he : box L A ≤ H) : Cheap D L H A := by
  obtain ⟨m,w,hw,_,hc,ho⟩ :=
    ribbon_of_large_tip h1 (A+L) 2 D A (by decide) hd (by omega) hz
  rw [Nat.add_sub_cancel_left] at hc ho
  change sumRange _ _ m ≤ box L A at hc
  change (h (A+L) 0 - 1)*w^2 ≤ 6*D*box L A at ho
  refine ⟨m,w,hw,Nat.le_trans ?_ (Nat.le_trans hc he),?_⟩
  · rw [shift _ 2, shift _ (d h1 (A+L) 0)]
    apply sumRange_mono
    intro j _
    unfold h at hz
    exact Nat.pow_le_pow_left (by omega) _
  · exact Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega : 0<h (A+L) 0-1))
      (Nat.le_trans ho (Nat.mul_le_mul_left _ he))

private theorem quiet_le (D L H A : Nat) : quiet (L+1) A ≤ rare D L H A := by
  unfold quiet rare
  split
  · rename_i hz
    have event : Cheap D L H A := by
      have hread : readOnes h1 D A (A+L-A+1) (0+0) = 0 := by
        unfold sumOddBit h at hz
        unfold readOnes
        rw [Nat.add_sub_cancel_left]
        exact Nat.eq_zero_of_le_zero (Nat.le_trans (monotone _ _ _ (L+1) (Nat.sub_le _ _))
          (Nat.le_of_eq hz))
      have hw := Ribbon.first (a:=h1) (D:=D) (A:=A) (t:=A+L) (j:=0) (u:=0)
        (by omega) (Nat.zero_le _)
      rw [hread] at hw
      exact ⟨1,0,hw,by simp [sumRange],by simp⟩
    simp [event]
  · omega

private theorem first_moment (D L H n : Nat) (hd : 1 ≤ D) :
    (H+1) * sumRange large L n ≤
      (H+1) * sumRange (rare D L H) 0 n + sumRange (box L) 0 n := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    have step : (H+1)*large (L+n) ≤ (H+1)*rare D L H n + box L n := by
      rw [Nat.add_comm L n]
      unfold large rare
      split
      · rename_i hz
        by_cases he : box L n ≤ H
        · simp [captured D L H n hd hz he]
        · rw [Nat.mul_one]; omega
      · simp
    simp only [sumRange, Nat.zero_add, Nat.mul_add]
    omega


private theorem rare_large (test : MeanTest) : ZeroMean large := by
  intro B
  obtain ⟨D,L,H,K,hd,h⟩ := test (3*B)
  refine ⟨K + 3 * (B * sumRange large 0 L), ?_⟩
  intro n hn
  obtain ⟨h1,h2⟩ := h n (by omega)
  have h3 : 3*B * sumRange large L n ≤ 2*n := by
    have hc := Nat.mul_le_mul_left (3*B) (first_moment D L H n hd)
    rw [Nat.mul_add, Nat.mul_left_comm (3*B) (H+1),
      Nat.mul_left_comm (3*B) (H+1)] at hc
    have hu := Nat.mul_le_mul_left (H+1) h1
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < H+1)
    rw [Nat.mul_left_comm (H+1) 2]
    omega
  have hc := monotone large 0 n (L+n) (by omega)
  rw [cat, Nat.zero_add] at hc
  have hp := Nat.mul_le_mul_left B hc
  rw [Nat.mul_add] at hp
  rw [Nat.mul_assoc] at h3
  omega

private theorem second_moment (test : MeanTest) :
    ∃ C K, ∀ n, K ≤ n → sumRange (fun s => (excess s)^2) 0 n ≤ C*n := by
  obtain ⟨D,L,H,K,_,hwin⟩ := test 1
  refine ⟨2*(H+1)+2,K,?_⟩
  have step (s : Nat) : (excess s)^2 ≤ 2*box L s+2 := by
    have e1 := monotone (fun i => sumRange (fun t => charge 2 (d h1 t i)) s (L+1))
      0 1 (L+1) (by omega)
    have e2 := monotone (fun t => charge 2 (d h1 t 0)) s 1 (L+1) (by omega)
    have le := Nat.le_trans e2 (by simpa only [sumRange,Nat.zero_add,box,energy] using e1 :
      sumRange (fun t => charge 2 (d h1 t 0)) s (L+1) ≤ box L s)
    simp only [sumRange,Nat.zero_add,Nat.add_zero] at le
    change charge 2 (h s 0) ≤ box L s at le
    unfold excess
    by_cases hz : 2 ≤ h s 0
    · rw [charge, ite_eq_left hz] at le
      have hu : (h s 0 - 1)^2 ≤ 2*(h s 0 - 2)^2+2 := by
        rw [show h s 0 - 1 = (h s 0 - 2)+1 by omega]
        generalize h s 0 - 2 = v
        by_cases hv : v = 0
        · subst v; decide
        · obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv
          grind
      omega
    · simp [show h s 0 - 1 = 0 by omega]
  have sum (n : Nat) : sumRange (fun s => (excess s)^2) 0 n ≤
      2 * sumRange (box L) 0 n + 2*n := by
    induction n with
    | zero => simp [sumRange]
    | succ n ih =>
      have := step n
      simp only [sumRange,Nat.zero_add]
      omega
  intro n hn
  have ht := (hwin n hn).2
  rw [Nat.one_mul] at ht
  rw [Nat.add_mul, Nat.mul_assoc]
  have := sum n
  omega

private theorem tail_mean (test : MeanTest) : ZeroMean excess := by
  obtain ⟨C,K,hC⟩ := second_moment test
  intro B
  let M := 2*B*C+1
  obtain ⟨J,hJ⟩ := rare_large test (2*B*M)
  refine ⟨J+K, ?_⟩
  have step (s : Nat) : M * excess s ≤ (excess s)^2 + M^2 * large s := by
    by_cases le : M ≤ excess s
    · rw [Nat.pow_two]
      exact Nat.le_trans (Nat.mul_le_mul_right _ le) (Nat.le_add_right ..)
    · unfold large
      split
      · rw [Nat.mul_one, Nat.pow_two M]
        exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_not_ge le)) (Nat.le_add_left ..)
      · rename_i h
        simp [excess, show Conjecture.h s 0 - 1 = 0 by omega]
  have aux (n : Nat) : M * sumRange excess 0 n ≤
      sumRange (fun s => (excess s)^2) 0 n + M^2 * sumRange large 0 n := by
    induction n with
    | zero => simp [sumRange]
    | succ n ih =>
      have := step n
      simp only [sumRange,Nat.zero_add,Nat.mul_add]
      omega
  intro n hn
  have ha := Nat.mul_le_mul_left (2*B) (aux n)
  rw [Nat.mul_add, Nat.mul_left_comm (2*B) M, Nat.pow_two,
    Nat.mul_assoc M M, Nat.mul_left_comm (2*B) M, ← Nat.mul_assoc (2*B) M] at ha
  have hb := Nat.mul_le_mul_left M (hJ n (by omega))
  have hc := Nat.mul_le_mul_left (2*B) (hC n (by omega))
  rw [← Nat.mul_assoc (2*B) C] at hc
  have hm := Nat.mul_le_mul_right n (by unfold M; omega : 2*B*C ≤ M)
  apply Nat.le_of_mul_le_mul_left _ (by unfold M; omega : 0 < M)
  rw [Nat.mul_assoc 2 B, Nat.mul_left_comm M 2] at ha
  omega

/-- Simultaneous averaged bounds on the sampled parity patterns and
squared excess above two imply natural density one for the full roots. -/
theorem density_one_of_mean_test (test : MeanTest) : ZeroMean failure := by
  apply density_transfer (tail_mean test)
  intro B
  obtain ⟨D,L,H,K,_,h⟩ := test B
  refine ⟨L+1,K,?_⟩
  intro n hn
  exact Nat.le_trans (Nat.mul_le_mul_left B (sumRange_mono _ _ 0 n
    (fun j _ => quiet_le D L H (0+j)))) (h n hn).1

end Conjecture.RibbonTransfer
