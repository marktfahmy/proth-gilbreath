import Conjecture.GridExposure

namespace Conjecture.ConeContent
open GridExposure

private theorem propagate {q x y : Nat} (hx : q ∣ x) (hd : q ∣ absDiff x y) :
    q ∣ y := by
  unfold absDiff at hd
  by_cases h : x ≤ y
  · rw [Nat.sub_eq_zero_of_le h,Nat.zero_add] at hd
    simpa only [Nat.sub_add_cancel h] using Nat.dvd_add hd hx
  · have h' : y ≤ x := by omega
    rw [Nat.sub_eq_zero_of_le h',Nat.add_zero] at hd
    exact (Nat.dvd_sub_iff_right h' hx).mp hd

theorem spread (b : Nat → Nat) (q n s : Nat) (fit : s ≤ n) (start : q ∣ b s)
    (next : ∀ i, i < n → q ∣ absDiff (b i) (b (i+1))) :
    ∀ i, i ≤ n → q ∣ b i := by
  intro i hi
  by_cases lo : s ≤ i
  · induction lo with
    | refl => exact start
    | step _ ih => exact propagate (ih (by omega)) (next _ (by omega))
  · have rev (j : Nat) (hj : j ≤ s) : q ∣ b (s-j) := by
      induction j with
      | zero => simpa using start
      | succ j ih =>
        have step := next (s-(j+1)) (by omega)
        rw [show s-(j+1)+1=s-j by omega] at step
        apply propagate (ih (by omega))
        rwa [absDiff,Nat.add_comm,← absDiff] at step
    simpa only [show s-(s-i)=i by omega] using rev (s-i) (by omega)

-- No connectivity of the selected sites in successive rows is needed.
theorem transversal (a : Nat → Nat) (q u x n : Nat) :
    (∀ t, t ≤ n → ∃ i, t+i ≤ n ∧ q ∣ d a (u+t) (x+i)) ↔
    (∀ i, i ≤ n → q ∣ d a u (x+i)) := by
  constructor
  · induction n generalizing u with
    | zero =>
      intro h i hi
      obtain ⟨j,hj,hv⟩ := h 0 (by omega)
      rwa [show i=j by omega]
    | succ n ih =>
      intro h
      obtain ⟨s,hs,div⟩ := h 0 (by omega)
      have row := ih (u+1) (by
        intro t ht
        obtain ⟨i,hi,ok⟩ := h (t+1) (by omega)
        exact ⟨i,by omega,by rwa [show u+1+t=u+(t+1) by omega]⟩)
      apply spread (fun i => d a u (x+i)) q (n+1) s (by omega) div
      intro i hi
      have top := row i (by omega)
      rw [d, show x+i+1=x+(i+1) by omega] at top
      exact top
  · exact fun h t ht => ⟨0,by omega,cone_dvd a q u x n h t 0 (by omega)⟩

theorem chosen (a p : Nat → Nat) (q u x n : Nat)
    (fit : ∀ t, t ≤ n → x ≤ p t ∧ p t+t ≤ x+n) :
    (∀ t, t ≤ n → q ∣ d a (u+t) (p t)) ↔
    (∀ i, i ≤ n → q ∣ d a u (x+i)) := by
  constructor
  · intro h
    apply (transversal a q u x n).mp
    intro t ht
    have b := fit t ht
    exact ⟨p t-x, by omega, by rw [Nat.add_sub_of_le b.1]; exact h t ht⟩
  · intro h t ht
    have b := fit t ht
    have z := cone_dvd a q u x n h t (p t-x) (by omega)
    rwa [Nat.add_sub_of_le b.1] at z

theorem path (a p : Nat → Nat) (q u n : Nat)
    (walk : ∀ t, t<n → p (t+1) ≤ p t ∧ p t ≤ p (t+1)+1) :
    (∀ t, t ≤ n → q ∣ d a (u+t) (p t)) ↔
    (∀ i, i ≤ n → q ∣ d a u (p n+i)) := by
  apply chosen
  intro t ht
  have h : ∀ k, t ≤ k → k ≤ n → p k ≤ p t ∧ p t+t ≤ p k+k := by
    intro k tk
    induction tk with
    | refl => intro; omega
    | @step k _ ih =>
      intro b
      have x := ih (by omega)
      have y := walk k (by omega)
      change p (k+1) ≤ p t ∧ p t+t ≤ p (k+1)+(k+1)
      omega
  exact h n ht (by omega)

end Conjecture.ConeContent
