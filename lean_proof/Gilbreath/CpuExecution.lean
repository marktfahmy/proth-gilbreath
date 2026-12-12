import Gilbreath.Triangle

namespace Gilbreath.Cpu

/-- Mathematical value of the signed subtraction and conditional negation in
    cpu_ref.h:150–151. Signed machine bounds are proved separately below. -/
def signedDifference (a b : Nat) : Nat := Int.natAbs ((a : Int) - (b : Int))

theorem signedDifference_eq (a b : Nat) : signedDifference a b = absDiff a b := by
  unfold signedDifference absDiff
  omega

def store (a : Nat → Nat) (i v : Nat) : Nat → Nat :=
  fun j => if j = i then v else a j

/-- Increasing-index stores, with both loads performed on the current memory.
    This is the actual in-place dependence order used by both CPU dense loops. -/
def densePrefix (a : Nat → Nat) : Nat → Nat → Nat
  | 0 => a
  | n+1 =>
    let cur := densePrefix a n
    store cur n (signedDifference (cur n) (cur (n+1)))

theorem densePrefix_exact (a : Nat → Nat) (n i : Nat) :
    densePrefix a n i = if i < n then absDiff (a i) (a (i+1)) else a i := by
  induction n generalizing i with
  | zero => simp [densePrefix]
  | succ n ih =>
    simp only [densePrefix, store, signedDifference_eq]
    rw [ih n, ih (n+1)]
    simp only [Nat.lt_irrefl, Nat.not_lt_of_ge (Nat.le_succ n), ↓reduceIte]
    rw [ih i]
    by_cases he : i = n
    · subst i; simp
    · by_cases hl : i < n
      · simp [he, hl, show i < n+1 by omega]
      · simp [he, hl, show ¬ i < n+1 by omega]

/-- The source's first-column loop. `len` is the current valid prefix length;
    one update produces len-1 entries before testing row[0]. -/
def firstColumnLoop : Nat → Nat → (Nat → Nat) → Bool
  | 0, _, _ => true
  | remaining+1, len, a =>
    let next := densePrefix a (len-1)
    decide (next 0 = 1) && firstColumnLoop remaining (len-1) next

theorem firstColumnLoop_sound (count len : Nat) (a : Nat → Nat)
    (hsize : count < len) (h : firstColumnLoop count len a = true) :
    ∀ k, 1 ≤ k → k ≤ count → row a k 0 = 1 := by
  induction count generalizing len a with
  | zero => intro k hk hn; omega
  | succ count ih =>
    simp only [firstColumnLoop, Bool.and_eq_true, decide_eq_true_eq] at h
    intro k hk hn
    by_cases he : k = 1
    · subst k
      simpa [densePrefix_exact, show 0 < len-1 by omega] using h.1
    · have hk' : 1 ≤ k-1 := by omega
      have hrow := ih (len-1) (densePrefix a (len-1)) (by omega) h.2 (k-1) hk' (by omega)
      have hagree : row (densePrefix a (len-1)) (k-1) 0 =
          row (row a 1) (k-1) 0 := by
        apply row_locality
        intro j _ hj
        simp [densePrefix_exact, show j < len-1 by omega]
      rw [hagree, ← row_add] at hrow
      simpa [show 1+(k-1)=k by omega] using hrow

def verifyFirstColumn (input : List Nat) (K : Nat) : Bool :=
  decide (K+1 ≤ input.length) && decide (input[0]! = 2) &&
    decide (input[1]! = 3) && firstColumnLoop K (K+1) (fun i => input[i]!)

theorem verifyFirstColumn_sound (input : List Nat) (K : Nat)
    (h : verifyFirstColumn input K = true) :
    ∀ k, 1 ≤ k → k ≤ K → row (fun i => input[i]!) k 0 = 1 := by
  simp only [verifyFirstColumn, Bool.and_eq_true, decide_eq_true_eq] at h
  exact firstColumnLoop_sound K (K+1) (fun i => input[i]!) (by omega) h.2

theorem absDiff_bound (a b B : Nat) (ha : a ≤ B) (hb : b ≤ B) :
    absDiff a b ≤ B := by unfold absDiff; omega

theorem densePrefix_bound (a : Nat → Nat) (n B : Nat)
    (h : ∀ i, i ≤ n → a i ≤ B) :
    ∀ i, i < n → densePrefix a n i ≤ B := by
  intro i hi
  rw [densePrefix_exact, ite_eq_left hi]
  exact absDiff_bound _ _ B (h i (by omega)) (h (i+1) (by omega))

/-- All intermediate subtraction and conditional-negation values fit int64_t
    whenever the unsigned prime entries satisfy the supported limit bound. -/
theorem signed_int64_safe (a b : Nat) (ha : a ≤ 10^18) (hb : b ≤ 10^18) :
    -(2^63 : Int) ≤ (a : Int)-(b : Int) ∧
    (a : Int)-(b : Int) < 2^63 ∧ signedDifference a b < 2^63 := by
  rw [signedDifference_eq]
  unfold absDiff
  omega

/-- The source's two scans have the same Boolean result as this increasing-index
    scan; the split at core_lim only affects last_gt1 bookkeeping. -/
def scanBinary (a : Nat → Nat) (len : Nat) : Bool :=
  (List.range len).all (fun i => decide (a i ≤ 1))

theorem scanBinary_iff (a : Nat → Nat) (len : Nat) :
    scanBinary a len = true ↔ BinaryOn a 0 len := by
  simp [scanBinary, BinaryOn]

/-- Successful-return projection of cpu_gilbreath_dense, in numbers of steps.
    The empty valid domain in its loop fails, including at the final step. -/
def settleLoop : Nat → Nat → (Nat → Nat) → Option Nat
  | fuel, len, a =>
    if len = 0 then none
    else if scanBinary a len then some 0
    else match fuel with
      | 0 => none
      | fuel+1 =>
        (settleLoop fuel (len-1) (densePrefix a (len-1))).map Nat.succ

theorem settleLoop_sound (fuel len : Nat) (a : Nat → Nat) (s : Nat)
    (h : settleLoop fuel len a = some s) :
    s ≤ fuel ∧ s < len ∧ BinaryOn (row a s) 0 (len-s) := by
  induction fuel generalizing len a s with
  | zero =>
    simp only [settleLoop] at h
    split at h
    · contradiction
    · rename_i hn
      split at h
      · rename_i hb
        have hs : s=0 := by simpa using h.symm
        subst s
        exact ⟨by omega, by omega, (scanBinary_iff a len).mp hb⟩
      · contradiction
  | succ fuel ih =>
    simp only [settleLoop] at h
    split at h
    · contradiction
    · rename_i hn
      split at h
      · rename_i hb
        have hs : s=0 := by simpa using h.symm
        subst s
        exact ⟨by omega, by omega, (scanBinary_iff a len).mp hb⟩
      · cases he : settleLoop fuel (len-1) (densePrefix a (len-1)) with
        | none => simp [he] at h
        | some t =>
          have hs : s=t+1 := by simpa [he] using h.symm
          subst s
          have ht := ih (len-1) (densePrefix a (len-1)) t he
          refine ⟨by omega, by omega, ?_⟩
          intro i hi hj
          have hb := ht.2.2 i hi (by omega)
          have heq : row (densePrefix a (len-1)) t i = row (row a 1) t i := by
            apply row_locality
            intro j _ hj'
            simp [densePrefix_exact, show j<len-1 by omega]
          rw [heq, ← row_add] at hb
          simpa [Nat.add_comm] using hb

/-- Source nh==0 early return is a successful row 1; all other returns are
    the loop's successful row s+1. This models the settlement fields only. -/
def denseSettlement (input : List Nat) (maxSteps : Nat) : Option Nat :=
  if input.isEmpty then some 1
  else (settleLoop maxSteps input.length (fun i => input[i]!)).map Nat.succ

theorem denseSettlement_sound (input : List Nat) (maxSteps K : Nat)
    (h : denseSettlement input maxSteps = some K) :
    1 ≤ K ∧ K ≤ maxSteps+1 ∧
    BinaryOn (row (fun i => input[i]!) (K-1)) 0 (input.length-(K-1)) := by
  unfold denseSettlement at h
  split at h
  · rename_i he
    have hs : K=1 := by simpa using h.symm
    subst K
    have hl : input.length=0 := by simpa using he
    refine ⟨by omega, by omega, ?_⟩
    intro i _ hi
    simp [hl] at hi
  · cases he : settleLoop maxSteps input.length (fun i => input[i]!) with
    | none => rw [he] at h; contradiction
    | some s =>
      rw [he] at h
      have hs : K=s+1 := by simpa only [Option.map_some, Option.some.injEq] using h.symm
      subst K
      have hb := settleLoop_sound maxSteps input.length (fun i => input[i]!) s he
      exact ⟨by omega, by omega, by simpa using hb.2.2⟩

end Gilbreath.Cpu
