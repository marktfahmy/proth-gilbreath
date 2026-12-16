import Conjecture.TurnLift

namespace Conjecture.TurnAggregate
open TurnSpan TurnCode TurnMinors RootLyapunov ShiftMaskSum

-- Count with the exact loss from the set bits of each alignment delay.
theorem dyadic (q w a : Nat) (f : Nat → Nat) (u : Nat)
    (pay : ∀ i, i<2^w → a ≤ f (u+i)*q^(ones w i)) :
    a*(q+1)^w ≤ sumRange f u (2^w)*q^w := by
  induction w generalizing a u f with
  | zero =>
    have h := pay 0 (by decide)
    simpa [sumRange,ones] using h
  | succ w ih =>
    have lo := ih a f u (fun i hi => by
      have h := pay i (by rw [Nat.pow_succ]; omega)
      rwa [TurnProfile.low w i hi] at h)
    have up := ih a (fun i => f i*q) (u+2^w) (fun i hi => by
      have h := pay (2^w+i) (by rw [Nat.pow_succ]; omega)
      rw [TurnProfile.high w i hi, Nat.pow_succ,← Nat.add_assoc] at h
      rw [Nat.mul_assoc,Nat.mul_comm q]
      exact h)
    have times (n : Nat) :
        sumRange (fun i => f i*q) (u+2^w) n = sumRange f (u+2^w) n * q := by
      induction n with
      | zero => simp [sumRange]
      | succ n z => rw [sumRange,sumRange,z,Nat.add_mul]
    rw [times] at up
    have both := Nat.add_le_add (Nat.mul_le_mul_right q lo) up
    rw [Nat.pow_succ, Nat.pow_succ 2,Nat.mul_two,TurnSplit.cat,Nat.pow_succ q]
    rw [← Nat.mul_assoc, Nat.mul_add, Nat.mul_one,Nat.add_mul]
    rw [Nat.mul_assoc, Nat.mul_assoc _ q, Nat.mul_comm q (q^w)] at both
    simpa only [Nat.mul_assoc] using both

theorem incidence {B J E w : Nat} {js : List Nat} (size : js.length=J)
    (W : Nat → Nat → Vec)
    (code : ∀ δ, δ<2^w → Strong (B+δ) (E/2^(ones w δ)) (W δ) js) :
    (E+1)^J*(2^J+1)^w ≤
      sumRange (fun δ => count (B+δ) js (W δ)) 0 (2^w)*(2^J)^w := by
  apply dyadic
  intro i fit
  rw [Nat.zero_add]
  have h := many (code i fit)
  rw [size] at h
  let q := 2^(ones w i)
  have pos : 0<q := Nat.pow_pos (by decide)
  have step : E+1 ≤ (E/q+1)*q := by
    apply Nat.le_of_not_gt
    intro bad
    have := Nat.mod_add_div E q
    have := Nat.mod_lt E pos
    rw [Nat.succ_mul,Nat.mul_comm] at bad
    omega
  have pow := Nat.pow_le_pow_left step J
  rw [Nat.mul_pow] at pow
  rw [Nat.pow_right_comm]
  exact Nat.le_trans pow (Nat.mul_le_mul_right _ h)


open RankObstructions TurnGreedyCode RecordLoss TurnTileRank

theorem decompose (w δ : Nat) (lt : δ<2^w) :
    ∃ ms, jumps ms=δ ∧ ms.length=ShiftMaskSum.ones w δ := by
  induction w generalizing δ with
  | zero =>
    have : δ=0 := by omega
    exact ⟨[], by rw [this]; exact ⟨rfl,rfl⟩⟩
  | succ w ih =>
    by_cases low : δ<2^w
    · rw [TurnProfile.low w δ low]
      exact ih δ low
    rw [Nat.pow_succ] at lt
    obtain ⟨i,eq⟩ := Nat.exists_eq_add_of_le (show 2^w≤δ by omega)
    obtain ⟨l,a,b⟩ := ih i (by omega)
    exact ⟨w::l,by rw [jumps,a,eq],by rw [eq,TurnProfile.high w i (by omega),List.length_cons,b]⟩

-- For each delay start from the actual base matrix. The returned
-- elimination trees count column tuples in its span before filtering.
theorem across {s w E : Nat} {js : List Nat} (r t : Nat)
    (gs : Nat → List Vec)
    (code : Strong (2^w) E (vec s (2^w)) js)
    (fit : TurnPacking.Enclosed (2^w) r t js)
    (space : 2^w≤r+1) (div : 2^w ∣ r+1)
    (bases : ∀ δ, δ<2^w → Base h1 (pathColumn h1 s) (2^w) (r-δ) t δ (gs δ)) :
    ∃ W : Nat → Nat → Vec,
      (∀ δ, δ<2^w → ∀ i∈js, Gen (2^w+δ) (gs δ) (W δ i) ∧
        Same (2^w) (vec s (2^w) i) (d (W δ i) δ)) ∧
      (E+1)^js.length*(2^js.length+1)^w ≤
        sumRange (fun δ => count (2^w+δ) js (W δ)) 0 (2^w)*(2^js.length)^w := by
  classical
  have step (δ : Nat) (lt : δ<2^w) :
      ∃ V, Strong (2^w+δ) (E/2^(ShiftMaskSum.ones w δ)) V js ∧
        ∀ i∈js, Gen (2^w+δ) (gs δ) (V i) ∧
          Same (2^w) (vec s (2^w) i) (d (V i) δ) := by
    obtain ⟨ms,eq,len⟩ := decompose w δ lt
    have high : TurnPacking.Enclosed (2^w) (r-δ) t js := by
      intro k hk
      have := fit k hk
      omega
    have base := bases δ lt
    have lifted := TurnLift.slab (ms:=ms) code high (by rw [eq]; exact base)
      (by rw [show r-δ+1+jumps ms=r+1 by omega]; exact div) (by omega)
    rwa [eq,len] at lifted
  let W := fun δ => if h : δ<2^w then Classical.choose (step δ h) else (fun _ _ => 0)
  refine ⟨W,?_,incidence rfl W ?_⟩
  · intro δ lt
    simp only [W,dite_eq_left lt]
    exact (Classical.choose_spec (step δ lt)).2
  · intro δ lt
    simp only [W,dite_eq_left lt]
    exact (Classical.choose_spec (step δ lt)).1

end Conjecture.TurnAggregate
