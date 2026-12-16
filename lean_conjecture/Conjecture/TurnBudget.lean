import Conjecture.TurnLanes

namespace Conjecture.TurnBudget
open TurnLanes TurnPairs ExploreNewton TurnSplit RecordLoss MeshContent RootLyapunov

def height (s D k : Nat) := value h1 s (min s (first D k))

def sum3 (s D k : Nat) := height s D k + height s D (k+1) + height s D (k+2)

-- Surviving pairs must be wholly within a plateau, including both endpoints.
def good (s D u P k : Nat) :=
  if P≤k+1 ∧ 0<k ∧ last D k≤s ∧ value h1 s (first D k)=value h1 s (last D k)
  then hit (word D u) (lane s D u) k else 0

theorem bounds (s D k : Nat) :
    3*value h1 s s ≤ sum3 s D k ∧ sum3 s D k ≤ 3*value h1 s 0 := by
  have all (i : Nat) : value h1 s s ≤ height s D i ∧ height s D i ≤ value h1 s 0 :=
    ⟨DivisorGrid.down _ _ _ _ (Nat.min_le_left _ _) (Nat.le_refl _),
     DivisorGrid.down _ _ _ _ (Nat.zero_le _) (Nat.min_le_left _ _)⟩
  have := all k
  have := all (k+1)
  have := all (k+2)
  unfold sum3
  omega

private theorem telescope (s D k : Nat) :
    sum3 s D k = sum3 s D (k+1) + (height s D k-height s D (k+3)) := by
  have le : height s D (k+3) ≤ height s D k :=
    DivisorGrid.down h1 s (min s (first D k)) (min s (first D (k+3))) (by unfold first; rw [Nat.add_mul]; omega)
      (Nat.min_le_left _ _)
  unfold sum3
  rw [show k+1+1=k+2 by rfl, show k+1+2=k+3 by rfl]
  omega

def credit (s D u P k : Nat) :=
  if P≤k+1 then bank (word D u) (lane s D u) k else 0

theorem pay {s D u P k : Nat} (hu : u<D) :
    (if P≤k+1 then event (word D u) (lane s D u) k else 0) +
      credit s D u P k + 4*sum3 s D (k+1) ≤
    4*(good s D u P k + (if k=0 then 1 else 0) + (if last D k≤s then 0 else 1)) +
      credit s D u P (k+1) + 4*sum3 s D k := by
  rw [telescope s D k]
  have e := charge (word D u) (lane s D u) k
  have h : hit (word D u) (lane s D u) k ≤ 1 := by unfold hit; split <;> omega
  have l : 0<k → last D k≤s → height s D (k+3)=height s D k →
      value h1 s (first D k)=value h1 s (last D k) := by
    intro pos fit same
    have hd : 0<D := by omega
    have lo : first D k≤last D k := by rw [TurnLanes.length D k hd pos]; omega
    have hi : last D k ≤ min s (first D (k+3)) := by unfold first last at *; omega
    have a := DivisorGrid.down h1 s _ _ lo fit
    have b := DivisorGrid.down h1 s _ _ hi (Nat.min_le_left _ _)
    unfold height at same
    rw [Nat.min_eq_right (show first D k≤s by omega)] at same
    omega
  have le : height s D (k+3) ≤ height s D k :=
    DivisorGrid.down h1 s (min s (first D k)) (min s (first D (k+3))) (by unfold first; rw [Nat.add_mul]; omega)
      (Nat.min_le_left _ _)
  unfold credit
  by_cases before : P≤k+1
  · simp only [before,show P≤k+1+1 by omega,ite_true]
    by_cases hk : k=0
    · rw [ite_eq_left hk]; omega
    by_cases fit : last D k≤s
    · by_cases eq : height s D (k+3)=height s D k
      · rw [good,ite_eq_left ⟨before,by omega,fit,l (by omega) fit eq⟩]; omega
      · omega
    · rw [ite_eq_right fit]; omega
  · rw [ite_eq_right before,ite_eq_right before]
    omega

theorem count {s D u P n : Nat} (hu : u<D) (prior : (n+1)*D ≤ s+2) :
    bendWork (word D u) (lane s D u) (n+1) -
      bendWork (word D u) (lane s D u) (min P (n+1)) ≤
    4*sumRange (good s D u P) 0 n + 12*(value h1 s 0-value h1 s s)+11 := by
  let a := word D u
  let p := lane s D u
  have aux (k : Nat) (hk : k≤n) :
      bendWork a p (k+1) + 4*sum3 s D k ≤
      bendWork a p (min P (k+1)) + 4*sumRange (good s D u P) 0 k +
      credit s D u P k + 4*sum3 s D 0 +
      (if k=0 then 0 else 4) + (if k=n then 4 else 0) := by
    induction k with
    | zero => simp [bendWork, sumRange]; omega
    | succ k ih =>
      specialize ih (by omega)
      rw [bendWork,sumRange,Nat.zero_add]
      have step : bendWork a p (min P (k+1+1)) +
          (if P≤k+1 then event a p k else 0) =
          bendWork a p (min P (k+1)) + event a p k := by
        by_cases h : P≤k+1
        · simp [h, Nat.min_eq_left h,Nat.min_eq_left (show P≤k+1+1 by omega)]
        · rw [Nat.min_eq_right (by omega),Nat.min_eq_right (by omega),ite_eq_right h,bendWork]
          omega
      have close : k+1<n → last D k≤s := by
        intro l
        have := Nat.mul_le_mul_right D (show k+3≤n+1 by omega)
        unfold last
        omega
      have z := pay (s:=s) (P:=P) (k:=k) hu
      change (if P≤k+1 then event a p k else 0) + _ + _ ≤ _ at z
      have z₁ : (if k=0 then 0 else 4) + 4*(if k=0 then 1 else 0) = 4 := by by_cases h : k=0 <;> simp [h]
      have z₂ : 4*(if last D k≤s then 0 else 1) ≤ (if k+1=n then 4 else 0) := by
        split <;> split <;> try omega
      rw [ite_eq_right (show k≠n by omega)] at ih
      rw [ite_eq_right (show k+1≠0 by omega)]
      omega
  have e := aux n (Nat.le_refl _)
  have l := bounds s D 0
  have h := bounds s D n
  have top : credit s D u P n ≤ 3 := by
    unfold credit bank obs bit
    split <;> omega
  unfold a p at e
  have : (if n=0 then 0 else 4)≤4 := by split <;> omega
  simp only [ite_true] at e
  omega

theorem test {s D u n m : Nat} (hu : u<D)
    (prior : (n+1)*D≤s+2) (endpt : s+2≤(n+2)*D) (size : n+1<2^m)
    (w d₀ : Nat) (take : Nat → Nat → Nat)
    (valid : ∀ r i, take r i ≠ 0 →
       2^w ≤ r ∧ i+r ≤ n+1 ∧ take r i ≤ d (word D u) r i % 2) :
    ShiftMaskSum.slice m d₀ (fun r => ShiftMaskMass.total (take r) (2^m)) ≤
      (23 + 8*sumRange (good s D u (2^w)) 0 n +
        24*(value h1 s 0-value h1 s s)) * (2^m * 6^d₀) := by
  have h := HighBends.budget _ _ (n+1) m w d₀ (sampled hu endpt) size (by omega) take valid
  have h₁ := count (n:=n) (s:=s) (P:=2^w) hu prior
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (by omega))

end Conjecture.TurnBudget
