import Conjecture.Extremal

namespace Conjecture.ExploreLab

/-- A path from input j to position i at row t. Every subtracted
neighbor is at most M and the sum of the neighbors is U. Neither a
larger-parent choice nor a shortest-path choice is required. -/
inductive Route (a : Nat → Nat) (j M : Nat) : Nat → Nat → Nat → Prop where
  | start : Route a j M 0 j 0
  | along {t i U} (h : Route a j M t i U) (b : d a t (i+1) ≤ M) :
      Route a j M (t+1) i (U + d a t (i+1))
  | across {t i U} (h : Route a j M t (i+1) U) (b : d a t i ≤ M) :
      Route a j M (t+1) i (U + d a t i)

private theorem budget {a : Nat → Nat} {j M t i U : Nat} (p : Route a j M t i U) :
    (U ≤ a j ∧ d a t i + U = a j) ∨ (a j < U ∧ d a t i ≤ M) := by
  induction p with
  | start => exact .inl ⟨Nat.zero_le _, rfl⟩
  | along _ b ih => rw [d]; unfold absDiff; omega
  | across _ b ih => rw [d]; unfold absDiff; omega

/-- Two paths from the same input to the last two parents. The difference
between the clipped path costs approximates the tip with additive error M.
For a tip above M the clipped difference is itself an upper bound. If
neither path overspends, the unsigned cost difference is exact. -/
theorem collision {a : Nat → Nat} {j M t i U V : Nat}
    (l : Route a j M t i U) (r : Route a j M t (i+1) V) :
    let x := absDiff (min U (a j)) (min V (a j))
    d a (t+1) i ≤ max M x ∧ x ≤ d a (t+1) i + M ∧
      (U ≤ a j → V ≤ a j → d a (t+1) i = absDiff U V) := by
  have hl := budget l
  have hr := budget r
  rw [d]
  dsimp only [absDiff]
  omega

private theorem leftOnly (a : Nat → Nat) (i t : Nat)
    (z : ∀ k, i < k → k ≤ i+t → a k = 0) : d a t i = a i := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h := cone_cap a t (i+1) 0 (by
      intro k l r
      exact Nat.le_of_eq (z k (by omega) (by omega)))
    rw [d, ih (by intro k l r; exact z k l (by omega))]
    unfold absDiff
    omega

private theorem rightOnly (a : Nat → Nat) (i t : Nat)
    (z : ∀ k, i ≤ k → k < i+t → a k = 0) : d a t i = a (i+t) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    have h := cone_cap a t i 0 (by
      intro k l r
      exact Nat.le_of_eq (z k l (by omega)))
    rw [d, ih (i+1) (by intro k l r; exact z k (by omega) (by omega))]
    rw [show i+1+t = i+(t+1) by omega]
    unfold absDiff
    omega

private theorem endsOnly (a : Nat → Nat) (i t : Nat)
    (z : ∀ k, i < k → k < i+(t+1) → a k = 0) :
    d a (t+1) i = absDiff (a i) (a (i+(t+1))) := by
  rw [d, leftOnly a i t (by intro k l r; exact z k l (by omega)),
    rightOnly a (i+1) t (by intro k l r; exact z k (by omega) (by omega)),
    show i+1+t = i+(t+1) by omega]

private theorem firstTwo (a : Nat → Nat) (B t : Nat)
    (h0 : a 0 = B) (h1 : a 1 = B) (z : ∀ k, 1 < k → k ≤ t → a k = 0) :
    d a t 0 = if t%2 = 0 then B else 0 := by
  induction t with
  | zero => simpa only [d, Nat.zero_mod, ite_true] using h0
  | succ t ih =>
    rw [d, ih (by intro k l r; exact z k l (by omega))]
    have h := leftOnly a 1 t (by intro k l r; exact z k l (by omega))
    rw [show 0+1 = 1 from rfl, h, h1]
    unfold absDiff
    split <;> split <;> omega

private theorem flatJump (a : Nat → Nat) (A w i : Nat)
    (h : ∀ k, i ≤ k → k ≤ i+2^w → a k = 0 ∨ a k = A)
    (eq : a i = a (i+2^w)) : d a (2^w) i = 0 := by
  let b := topIndicator A a
  have hs : ∀ k, i ≤ k → k ≤ i+2^w → a k = A * b k := by
    intro k l r
    rcases h k l r with hk | hk
    · simp only [b, topIndicator, hk]; split <;> simp <;> omega
    · simp [b, topIndicator, hk]
  have cap := binary_cone b (2^w) i (by
    intro k _ _
    unfold b topIndicator
    split <;> omega)
  have hf := frobenius_jump b w 0 i
  simp only [Nat.zero_add, d] at hf
  have hb : b i = b (i+2^w) := by simp only [b, topIndicator, eq]
  rw [hb] at hf
  have hz : d b (2^w) i = 0 := by omega
  rw [scaled_cone a b _ i A hs, hz, Nat.mul_zero]

private theorem pulseRow (a : Nat → Nat) (P w A B : Nat)
    (hp : P = 2^w) (hp2 : 2 ≤ P) (hb : B ≤ A)
    (h0 : a 0 = B) (h1 : a 1 = B) (hP : a P = A)
    (z : ∀ k, 1 < k → k ≤ 2*P → k ≠ P → a k = 0) :
    d a P 0 = A-B ∧ d a P 1 = B ∧
    (∀ k, 1 < k → k < P → d a P k = 0) ∧ d a P P = A := by
  have middle : ∀ k, 1 < k → k < P → d a P k = 0 := by
    intro k kl kr
    rw [hp]
    apply flatJump a A w k
    · intro j l r
      by_cases e : j=P
      · exact .inr (by rwa [e])
      exact .inl (z j (by omega) (by omega) e)
    rw [z k kl (by omega) (by omega), z (k+2^w) (by omega) (by omega) (by omega)]
  have stay : ∀ k, 1 < k → k ≤ P → d a (P-1) k = A := by
    intro k kl kr
    induction n : P-k generalizing k with
    | zero =>
      have e : k=P := by omega
      rw [e, leftOnly a P (P-1) (by intro j l r; exact z j (by omega) (by omega) (by omega)), hP]
    | succ n ih =>
      have he := middle k kl (by omega)
      rw [show P = (P-1)+1 by omega, d] at he
      have hs := ih (k+1) (by omega) (by omega) (by omega)
      unfold absDiff at he
      omega
  have hlast : d a P P = A := by
    rw [leftOnly a P P (by intro j l r; exact z j (by omega) (by omega) (by omega)), hP]
  have odd : (P-1)%2 ≠ 0 := by
    cases w with
    | zero => simp at hp; omega
    | succ w => rw [Nat.pow_succ] at hp; omega
  have p0 : d a (P-1) 0 = 0 := by
    rw [firstTwo a B _ h0 h1 (by intro k l r; exact z k l (by omega) (by omega)),
        ite_eq_right odd]
  have p1 : d a (P-1) 1 = A-B := by
    rw [show P-1 = P-2+1 by omega]
    rw [endsOnly a 1 (P-2) (by intro k l r; exact z k l (by omega) (by omega)),
        show 1+(P-2+1) = P by omega, hP, h1]
    unfold absDiff
    omega
  refine ⟨?_, ?_, middle, hlast⟩
  · rw [show P = P-1+1 by omega, d, p0, show 0+1=1 from rfl, p1]
    unfold absDiff; omega
  · rw [show P = P-1+1 by omega, d, p1, stay (1+1) (by omega) (by omega)]
    unfold absDiff; omega

private theorem drain (a : Nat → Nat) (B t : Nat)
    (h : a 1 = B) (z : ∀ k, 1 < k → k ≤ t → a k = 0) :
    let u := d a t 0
    (t*B ≤ a 0 ∧ u+t*B = a 0) ∨ (a 0 < t*B ∧ u ≤ B) := by
  dsimp only
  induction t with
  | zero => simp [d]
  | succ t ih =>
    have hi := ih (by intro k l r; exact z k l (by omega))
    rw [d, show 0+1=1 from rfl, leftOnly a 1 t (by intro k l r; exact z k l (by omega)), h,
        Nat.succ_mul]
    unfold absDiff
    omega

/-- For any dyadic P at least two, take a spike of height A in the
middle of a length 2P+1 word and a pair of entries B at its left end.
The two extra entries can change the tip by (P−1)B. Below the threshold
P*B the change is within B of A−B. The baseline is arbitrary. -/
theorem dyadic_resonance (a : Nat → Nat) (P w A B C : Nat)
    (hp : P = 2^w) (hp2 : 2 ≤ P) (hb : B ≤ A)
    (h0 : a 0 = C+B) (h1 : a 1 = C+B) (hP : a P = C+A)
    (z : ∀ k, 1 < k → k ≤ 2*P → k ≠ P → a k = C) :
    let v := d a (2*P) 0
    (P*B ≤ A → v = (P-1)*B) ∧
    (A < P*B → A-B ≤ v+B ∧ v ≤ max B (A-B)) := by
  let b := fun j => a j - C
  have hshift : ∀ t i, 0 < t → i+t ≤ 2*P → d a t i = d b t i := by
    have lo : ∀ i, i ≤ 2*P → C ≤ a i := by
      intro i hi
      by_cases he : i = P
      · rw [he, hP]; omega
      by_cases hl : i ≤ 1
      · rcases (by omega : i=0 ∨ i=1) with e | e <;> rw [e] <;> omega
      rw [z i (by omega) hi he]; exact Nat.le_refl _
    intro t i ht fit
    induction t generalizing i with
    | zero => omega
    | succ t ih =>
      rw [d, d]
      by_cases he : t=0
      · rw [he]
        have h := lo i (by omega)
        have h' := lo (i+1) (by omega)
        simp only [d, b, absDiff]
        omega
      rw [ih i (by omega) (by omega), ih (i+1) (by omega) (by omega)]
  obtain ⟨p0,p1,mid,pP⟩ := pulseRow b P w A B hp hp2 hb
    (by dsimp [b]; omega) (by dsimp [b]; omega) (by dsimp [b]; omega)
    (by intro k l r e; dsimp [b]; rw [z k l r e, Nat.sub_self])
  have dr := drain (d b P) B (P-1) p1 (by intro k l r; exact mid k l (by omega))
  have edge : d (d b P) (P-1) 1 = A-B := by
    rw [show P-1 = P-2+1 by omega,
        endsOnly (d b P) 1 (P-2) (by intro k l r; exact mid k l (by omega)),
        show 1+(P-2+1) = P by omega, pP, p1]
    unfold absDiff
    omega
  have eq : P*B = (P-1)*B+B := by
    calc
      _ = (P-1+1)*B := congrArg (· * B) (by omega)
      _ = _ := Nat.succ_mul _ _
  dsimp only
  rw [hshift (2*P) 0 (by omega) (by omega), show 2*P = P+P by omega, d_restart,
      show d (d b P) P 0 = absDiff (d (d b P) (P-1) 0) (d (d b P) (P-1) 1) by
        conv => lhs; arg 2; rw [show P = P-1+1 by omega]
        rfl, edge]
  dsimp only at dr
  unfold absDiff
  omega

end Conjecture.ExploreLab
