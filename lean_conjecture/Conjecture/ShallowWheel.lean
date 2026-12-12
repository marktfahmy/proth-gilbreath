import Conjecture.Wheel210

namespace Conjecture.ShallowWheel

/-- A length-L block in the first difference of positive half-gaps, with L+2
unit positions and ordinary gaps at most ten. Only this window is constrained. -/
def Window (D L : Nat) (p g : Nat → Nat) : Prop :=
  (∀ j, j ≤ L+1 → (p j % 210).gcd 210 = 1) ∧
  (∀ j, j ≤ L → 1 ≤ g j ∧ g j ≤ 5 ∧ p (j+1) = p j + 2*g j) ∧
  (∀ j, j < L → absDiff (g j) (g (j+1)) = 0 ∨ absDiff (g j) (g (j+1)) = D)

def cutoff (D : Nat) := if D=2 then 13 else if D=4 then 6 else 2
def classOf (D : Nat) := if 5 ≤ D then 0 else D

/-- A continuation starts just after the last half-gap u, at residue r. -/
def canRun : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | n+1, c, r, u => (List.range 5).any fun j =>
    let g := j+1
    let r' := (r+2*g)%210
    decide (r'.gcd 210 = 1 ∧ (absDiff u g = 0 ∨ absDiff u g = c)) &&
      canRun n c r' g

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem window_bound {D L : Nat} (hD : D ≠ 1) {p g : Nat → Nat} (win : Window D L p g) :
    L ≤ cutoff D := by
  obtain ⟨sift,step,edge⟩ := win
  have follow (n i : Nat) (hi : i+n ≤ L) :
      canRun n (classOf D) (p (i+1)%210) (g i) = true := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      apply List.any_eq_true.mpr
      have ⟨hpos,hbound,hp⟩ := step (i+1) (by omega)
      have hh := step i (by omega)
      refine ⟨g (i+1)-1, List.mem_range.mpr (by omega), ?_⟩
      have next : (p (i+1)%210 + 2*g (i+1))%210 = p (i+1+1)%210 := by
        rw [Nat.mod_add_mod, hp]
      simp only [show g (i+1)-1+1 = g (i+1) by omega,next,Bool.and_eq_true,decide_eq_true_eq]
      refine ⟨⟨sift _ (by omega), ?_⟩, ih (i+1) (by omega)⟩
      have e := edge i (by omega)
      unfold classOf
      split
      · unfold absDiff at *; omega
      · exact e
  have cert : ∀ c : Fin 5, c.val ≠ 1 → ∀ r : Fin 210, r.val.gcd 210 = 1 →
      ∀ j : Fin 5, ((r.val+2*(j.val+1))%210).gcd 210 = 1 →
      canRun (cutoff c+1) c ((r.val+2*(j.val+1))%210) (j.val+1) = false := by decide
  have hc : classOf D < 5 ∧ classOf D ≠ 1 ∧ cutoff (classOf D) = cutoff D := by
    unfold classOf cutoff
    repeat' split
    all_goals omega
  by_cases h : cutoff D < L
  · have init := step 0 (Nat.zero_le _)
    have width : g 0 - 1 < 5 := by omega
    have first : (p 0 % 210 + 2 * (g 0 - 1 + 1)) % 210 = p 1 % 210 := by
      rw [show g 0-1+1=g 0 by omega, Nat.mod_add_mod, ← init.2.2]
    have stop := cert ⟨_,hc.1⟩ hc.2.1 ⟨_,Nat.mod_lt (p 0) (by decide)⟩
      (sift 0 (by omega)) ⟨_,width⟩ (by change ((p 0%210+2*(g 0-1+1))%210).gcd 210=1; rw [first]; apply sift; omega)
    change canRun (cutoff (classOf D)+1) (classOf D) ((p 0%210+2*(g 0-1+1))%210) (g 0-1+1) = false at stop
    rw [hc.2.2,first,show g 0-1+1=g 0 by omega] at stop
    have yes := follow (cutoff D+1) 0 (by omega)
    simp only [Nat.zero_add] at yes
    rw [stop] at yes
    contradiction
  · omega

def witnessGaps (D : Nat) : List Nat :=
  if D=2 then [5,3,3,3,1,3,3,5,3,1,3,3,3,5]
  else if D=4 then [5,1,5,1,5,1,5] else [3,3,3]

def witnessStart (D : Nat) := if D=2 then 1 else if D=4 then 187 else 11
def witnessPoint (D : Nat) : Nat → Nat
  | 0 => witnessStart D
  | j+1 => witnessPoint D j + 2*(witnessGaps D)[j]!

/-- All three cutoffs are attained on legal finite wheel windows. -/
theorem exact_window_length (D L : Nat) (hD : D ≠ 1) :
    (∃ p g, Window D L p g) ↔ L ≤ cutoff D := by
  constructor
  · rintro ⟨_,_,win⟩
    exact window_bound hD win
  · intro hl
    let c := if D = 2 then 2 else if D=4 then 4 else 0
    have hc : c=0 ∨ c=2 ∨ c=4 := by
      by_cases h2 : D=2 <;> by_cases h4 : D=4 <;> simp [c,h2,h4]
    have eq : cutoff c = cutoff D := by
      by_cases h2 : D=2 <;> by_cases h4 : D=4 <;> simp [c,cutoff,h2,h4]
    have e : c=0 ∨ c=D := by
      by_cases h2 : D=2 <;> by_cases h4 : D=4 <;> simp [c,h2,h4]
    have cert (v : Nat) (hv : v=0 ∨ v=2 ∨ v=4) :
        (∀ j : Fin (cutoff v+2), (witnessPoint v j%210).gcd 210=1) ∧
        (∀ j : Fin (cutoff v+1), 1 ≤ (witnessGaps v)[j.val]! ∧ (witnessGaps v)[j.val]! ≤ 5) ∧
        ∀ j : Fin (cutoff v), absDiff (witnessGaps v)[j.val]! (witnessGaps v)[j.val+1]! = 0 ∨
            absDiff (witnessGaps v)[j.val]! (witnessGaps v)[j.val+1]! = v := by
      rcases hv with rfl|rfl|rfl <;> decide
    obtain ⟨u,b,diff⟩ := cert c hc
    refine ⟨witnessPoint c, fun j => (witnessGaps c)[j]!, ?_, ?_, ?_⟩
    · intro j hj; exact u ⟨_,by omega⟩
    · intro j hj; exact ⟨(b ⟨j,by omega⟩).1, (b ⟨j,by omega⟩).2, rfl⟩
    · intro j hj
      have hd := diff ⟨j,by omega⟩
      change absDiff _ _ = 0 ∨ absDiff _ _ = D
      rcases hd with z|z
      · exact Or.inl z
      · rcases e with e|e
        · exact Or.inl (z.trans e)
        · exact Or.inr (z.trans e)

set_option maxRecDepth 8192 in
/-- The antecedent concerns only the specified window of actual prime gaps.
For D=0 this includes runs of identical half-gaps. -/
theorem prime_shallow_block_bound (D L i : Nat) (hD : D ≠ 1)
    (start : 7 < nthPrime (i+1))
    (small : ∀ j, j ≤ L → nthPrime (i+j+2) - nthPrime (i+j+1) ≤ 10)
    (block : ∀ j, j < L → h 1 (i+j) = 0 ∨ h 1 (i+j) = D) : L ≤ cutoff D := by
  let p := fun j => nthPrime (i+j+1)
  let g := fun j => h1 (i+j)
  apply window_bound hD (p:=p) (g:=g)
  refine ⟨?_,?_,?_⟩
  · intro j _
    let z := p j
    have hz : 7 < z := by
      cases j with
      | zero => exact start
      | succ j => exact Nat.lt_trans start (nthPrime_strict (by omega))
    have hp : IsPrime z := nthPrime_prime _
    have div := Nat.gcd_dvd_right 210 z
    have choice := hp.2 (Nat.gcd 210 z) div
    rw [← Nat.gcd_rec 210 (p j)]
    rcases choice with good|bad
    · exact good
    · have hdiv := Nat.gcd_dvd_left 210 z
      rw [bad] at hdiv
      have hl := Nat.le_of_dvd (by decide : 0<210) hdiv
      have chk : ∀ n : Fin 211, 7 < n.val → IsPrime n → ¬n.val ∣ 210 := by decide
      exact False.elim (chk ⟨z, by omega⟩ hz hp hdiv)
  · intro j hj
    have ho := prime_tail_odd (i+j)
    have hn := prime_tail_odd (i+j+1)
    have hlt := nthPrime_lt_succ (i+j+1)
    have cap := small j hj
    change nthPrime (i+j+2)%2 = 1 at hn
    change nthPrime (i+j+1)<nthPrime (i+j+2) at hlt
    change 1 ≤ (nthPrime (i+j+2)-nthPrime (i+j+1))/2 ∧
      (nthPrime (i+j+2)-nthPrime (i+j+1))/2 ≤ 5 ∧ nthPrime (i+j+2) =
      nthPrime (i+j+1)+2*((nthPrime (i+j+2)-nthPrime (i+j+1))/2)
    omega
  · exact block

/-- On the same minimal-cap 210-wheel background the next depth instead has
an infinite two-valued block; both symbols occur with bounded recurrence. -/
theorem depth_two_persistent :
    (∀ i, Obstruction.Sifted 210 (Obstruction.liftGap Wheel210.base i) ∧
      Obstruction.liftGap Wheel210.base i < Obstruction.liftGap Wheel210.base (i+1) ∧
      Obstruction.liftGap Wheel210.base (i+1) - Obstruction.liftGap Wheel210.base i ≤ 10) ∧
    (∀ i, 4 ≤ i → d Wheel210.base 2 i = 0 ∨ d Wheel210.base 2 i = 3) ∧
    (∀ k, d Wheel210.base 2 (4+32*k) = 0 ∧ d Wheel210.base 2 (23+32*k) = 3) := by
  have finite : ∀ j : Fin 36, 4 ≤ j.val →
      Wheel210.cell 2 j = 0 ∨ Wheel210.cell 2 j = 3 := by decide
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have pre (j : Nat) (hj : j ≤ i+1) : Obstruction.liftGap Wheel210.base j =
        Obstruction.liftGap (Wheel210.altered i) j := by
      apply Obstruction.liftGap_prefix
      intro n hn
      simp [Wheel210.altered, show n < Wheel210.launch i by unfold Wheel210.launch; omega]
    rw [pre i (by omega), pre (i+1) (by omega)]
    exact ⟨(Wheel210.inserted_wheel i).1 i,(Wheel210.inserted_wheel i).2 i⟩
  · intro i hi
    rw [Wheel210.background]
    exact finite ⟨_,(Wheel210.phase_steps _).1⟩ (by change 4 ≤ Wheel210.col i; simp [Wheel210.col, Nat.not_lt.mpr hi])
  · intro k
    rw [Wheel210.background,Wheel210.background]
    have h4 : Wheel210.col (4+32*k)=4 := by unfold Wheel210.col; split <;> omega
    have h23 : Wheel210.col (23+32*k)=23 := by unfold Wheel210.col; split <;> omega
    rw [h4,h23]
    decide

end Conjecture.ShallowWheel
