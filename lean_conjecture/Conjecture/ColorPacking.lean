import Conjecture.ColorGraft

namespace Conjecture.ColorPacking

open ColorGraft

/-- A prime either has a fixed color or its own bit in one block. Distinct
primes assigned random bits have distinct addresses. -/
structure Palette (B : Nat) where
  address : Nat → Option (Nat × Fin B)
  unique : ∀ q r a, address q = some a → address r = some a → q = r
  frozen : Nat → Bool

def decode (p : Palette B) (word : Nat → Nat) (q : Nat) : Bool :=
  match p.address q with
  | none => p.frozen q
  | some (i,j) => (word i).testBit j.val

/-- The prescribed color follows from frozen data or from a single winning
digit in the candidate's own block. -/
def prescribed (p : Palette B) (i target q : Nat) (value : Bool) : Prop :=
  match p.address q with
  | none => p.frozen q = value
  | some (u,j) => u=i ∧ target.testBit j.val = value

def pushDigit (a : Nat) (tail : Nat → Nat) : Nat → Nat
  | 0 => a
  | i+1 => tail i

def sumBelow : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => sumBelow n f + f n

/-- Sum over every possible first k digits of base A; later digits default to
zero. Taking f to be an indicator gives the number of assignments. -/
def wordSum (A : Nat) : Nat → ((Nat → Nat) → Nat) → Nat
  | 0, f => f (fun _ => 0)
  | k+1, f => sumBelow A (fun a => wordSum A k (fun tail => f (pushDigit a tail)))

noncomputable def miss (p : Palette B) (D k : Nat) (x : Nat → Nat)
    (word : Nat → Nat) : Nat := by
  classical
  exact if ∀ i, i<k → ¬Survives (decode p word) D (x i) then 1 else 0

/-- A finite prime-pair packing bound including shared, frozen small-prime
colors. The count is over uniformly and independently chosen B-bit blocks. -/
theorem prime_pair_packing {B k D : Nat} (p : Palette B) (x target : Nat → Nat)
    (fits : ∀ i, i<k → target i < 2^B)
    (red : ∀ i, i<k → ∀ q, IsPrime q → q ∣ x i → prescribed p i (target i) q true)
    (blue : ∀ i, i<k → ∀ q, IsPrime q → q ∣ x i+D → prescribed p i (target i) q false) :
    wordSum (2^B) k (fun _ => 1) = (2^B)^k ∧
      wordSum (2^B) k (miss p D k x) ≤ (2^B-1)^k := by
  classical
  let A := 2^B
  have sums (n c : Nat) : sumBelow n (fun _ => c) = n*c := by
    induction n with
    | zero => simp [sumBelow]
    | succ n ih => simp [sumBelow, ih, Nat.succ_mul]
  have monotone (n : Nat) (f g : Nat → Nat) (h : ∀ j, j<n → f j ≤ g j) :
      sumBelow n f ≤ sumBelow n g := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih => exact Nat.add_le_add (ih (fun j hj => h j (by omega))) (h n (by omega))
  have hole (n j c : Nat) : sumBelow n (fun i => if i=j then 0 else c) =
      (if j<n then n-1 else n)*c := by
    induction n with
    | zero => simp [sumBelow]
    | succ n ih =>
      simp only [sumBelow, ih]
      by_cases eq : j=n
      · subst j; simp
      · by_cases lt : j<n
        · have hr : (n-1).succ=n := by omega
          simp only [ite_eq_left lt, ite_eq_right (Ne.symm eq), ite_eq_left (show j<n+1 by omega),
            Nat.add_sub_cancel]
          rw [← Nat.succ_mul, hr]
        · simp [Ne.symm eq,lt,show ¬j<n+1 by omega, Nat.succ_mul]
  have mass (n c : Nat) : wordSum A n (fun _ => c) = A^n*c := by
    induction n with
    | zero => simp [wordSum]
    | succ n ih =>
      change sumBelow A (fun _ => wordSum A n (fun _ => c)) = _
      simp only [ih,sums,Nat.pow_succ]
      rw [← Nat.mul_assoc,Nat.mul_comm A (A^n)]
  have avoidance (n : Nat) (f : (Nat → Nat) → Nat) (want : Nat → Nat)
      (bound : ∀ word, f word ≤ 1) (inRange : ∀ i, i<n → want i < A)
      (exclude : ∀ word, 0 < f word → ∀ i, i<n → word i ≠ want i) :
      wordSum A n f ≤ (A-1)^n := by
    induction n generalizing f want with
    | zero => simpa [wordSum] using bound (fun _ => 0)
    | succ n ih =>
      let ub := fun v => if v=want 0 then 0 else (A-1)^n
      have step (v : Nat) (_ : v<A) :
          wordSum A n (fun w => f (pushDigit v w)) ≤ ub v := by
        by_cases eq : v=want 0
        · have z : (fun w => f (pushDigit v w)) = fun _ => 0 := by
            funext w
            by_cases hz : 0 < f (pushDigit v w)
            · exact False.elim (exclude _ hz 0 (by omega) eq)
            · omega
          rw [z, mass]
          simp [ub,eq]
        · simp only [ub,ite_eq_right eq]
          apply ih _ (fun i => want (i+1)) (fun _ => bound _)
            (fun i hi => inRange _ (by omega))
          intro w pos i hi
          exact exclude _ pos (i+1) (by omega)
      change sumBelow A _ ≤ _
      apply Nat.le_trans (monotone A _ ub step)
      simp only [ub,hole,ite_eq_left (inRange 0 (by omega)),Nat.pow_succ]
      exact Nat.le_of_eq (Nat.mul_comm ..)
  refine ⟨by simpa [A] using mass k 1, ?_⟩
  apply avoidance k _ target (by intro word; unfold miss; split <;> decide) fits
  intro word hm i hi matchDigit
  have no : ∀ j, j<k → ¬Survives (decode p word) D (x j) := by
    unfold miss at hm; split at hm
    · assumption
    · omega
  have read (q : Nat) (v : Bool) (hc : prescribed p i (target i) q v) : decode p word q = v := by
    cases he : p.address q with
    | none => simpa [decode,prescribed,he] using hc
    | some a =>
      obtain ⟨u,j⟩ := a
      simp only [prescribed,he] at hc
      simp [decode,he,hc.1,matchDigit,hc.2]
  exact no i hi ⟨fun q hq hd => read q true (red i hi q hq hd),
    fun q hq hd => read q false (blue i hi q hq hd)⟩

end Conjecture.ColorPacking
