import Std

namespace Conjecture.MinorSplit

/- Coordinates are shifted by one. P lives on {0,1,2}^n and Q on
   {0,1,2,3}^n. Counting by parity avoids charging the same lift twice. -/
abbrev ArrayBit := List Nat → Bool

def join (f g : ArrayBit) : ArrayBit := fun z => f z || g z
def cut (f : ArrayBit) (i : Nat) : ArrayBit := fun z => f (i::z)
def mix (f : ArrayBit) (i j : Nat) : ArrayBit := fun z => xor (f (i::z)) (f (j::z))

-- The second branch has only one possible coordinate in the smaller box.
def left (f : ArrayBit) := join (cut f 0) (cut f 2)
def right (big : Bool) (f : ArrayBit) :=
  if big then join (cut f 1) (cut f 3) else cut f 1

def occ (big : Bool) : Nat → ArrayBit → Nat
  | 0, f => (f []).toNat
  | n+1, f => occ big n (left f) + occ big n (right big f)

private theorem mono (b : Bool) (n : Nat) {f g : ArrayBit}
    (h : ∀ z, f z = true → g z = true) : occ b n f ≤ occ b n g := by
  induction n generalizing f g with
  | zero =>
    specialize h []
    simp only [occ]
    cases e : f [] <;> simp [e] at h ⊢
    simp [h]
  | succ n ih =>
    rw [occ, occ]
    apply Nat.add_le_add
    · apply ih
      intro z
      simp only [left,join,cut,Bool.or_eq_true]
      exact Or.imp (h _) (h _)
    · apply ih
      intro z
      cases b
      · exact h _
      simp only [right,ite_true,join,cut,Bool.or_eq_true]
      exact Or.imp (h _) (h _)

private theorem union_bound (b : Bool) (n : Nat) (g k : ArrayBit) :
    occ b n (join g k) ≤ occ b n g + occ b n k := by
  induction n generalizing g k with
  | zero =>
    simp only [occ,join]
    cases g [] <;> cases k [] <;> decide
  | succ n ih =>
    rw [occ,occ,occ]
    have e : left (join g k) = join (left g) (left k) := by
      funext u; simp [left,cut,join,Bool.or_assoc,Bool.or_left_comm,Bool.or_comm]
    have e' : right b (join g k) = join (right b g) (right b k) := by
      funext u; cases b <;> simp [right,cut,join,Bool.or_assoc,Bool.or_left_comm,Bool.or_comm]
    rw [e,e']
    have := ih (left g) (left k)
    have := ih (right b g) (right b k)
    omega

-- Cube sum in all coordinates, evaluated only on the smaller box.
def Cube : Nat → ArrayBit → ArrayBit → Prop
  | 0, p, q => p [] = q []
  | n+1, p, q => ∀ i, i ≤ 2 → Cube n (cut p i) (mix q i (i+1))

private theorem lin (n : Nat) {p q r s : ArrayBit}
    (h : Cube n p q) (k : Cube n r s) :
    Cube n (fun z => xor (p z) (r z)) (fun z => xor (q z) (s z)) := by
  induction n generalizing p q r s with
  | zero => simp only [Cube] at *; rw [h,k]
  | succ n ih =>
    intro i hi
    have a := ih (h i hi) (k i hi)
    have eq : mix (fun z => xor (q z) (s z)) i (i+1) =
        fun z => xor (mix q i (i+1) z) (mix s i (i+1) z) := by
      funext z
      unfold mix
      dsimp only
      cases q (i::z) <;> cases q ((i+1)::z) <;> cases s (i::z) <;> cases s ((i+1)::z) <;> rfl
    rw [eq]
    exact a

private theorem pair {n : Nat} {p q : ArrayBit} (h : Cube (n+1) p q)
    (i : Nat) (hi : i ≤ 1) : Cube n (mix p i (i+1)) (mix q i (i+2)) := by
  have a := lin n (h i (by omega)) (h (i+1) (by omega))
  have eq : (fun z => xor (mix q i (i+1) z) (mix q (i+1) (i+2) z)) =
      mix q i (i+2) := by
    funext z
    unfold mix
    cases q (i::z) <;> cases q ((i+1)::z) <;> cases q ((i+2)::z) <;> rfl
  rw [eq] at a
  exact a

def centre (n : Nat) := List.replicate n 1

/-- One nonzero cube sum forces complementary powers of two in the
    numbers of occupied residue classes of the two boxes. -/
theorem split {n : Nat} {p q : ArrayBit} (h : Cube n p q)
    (seed : p (centre n) = true) :
    ∃ a b : Nat, a+b=n ∧ 2^a ≤ occ false n p ∧ 2^b ≤ occ true n q := by
  induction n generalizing p q with
  | zero =>
    change p [] = true at seed
    change p [] = q [] at h
    exact ⟨0,0,rfl,by simp [occ,seed],by simp [occ,← h,seed]⟩
  | succ n ih =>
    let z := centre n
    change p (1::z) = true at seed
    rw [occ,occ]
    have sub (f : ArrayBit) (i : Nat) (b : Bool) (hi : i≤1 ∨ i=2 ∧ b=true) :
        occ b n (mix f i (i+1)) ≤ occ b n (left f) + occ b n (right b f) := by
      apply Nat.le_trans (mono b n (g:=join (left f) (right b f)) ?_)
      · exact union_bound _ _ _ _
      · intro u
        rcases hi with le|⟨rfl,rfl⟩
        · rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;>
            cases b <;> simp [mix,join,left,right,cut] <;> grind
        · simp [mix,join,left,right,cut]; grind
    by_cases outside : p (0::z) = true ∨ p (2::z) = true
    · obtain ⟨i,hi,o⟩ : ∃ i : Nat, (i=0 ∨ i=2) ∧ p (i::z)=true := by
        rcases outside with e|e
        · exact ⟨0,.inl rfl,e⟩
        · exact ⟨2,.inr rfl,e⟩
      obtain ⟨a,b,ab,u,v⟩ := ih (h i (by omega)) o
      obtain ⟨c,d,cd,w,y⟩ := ih (h 1 (by decide)) seed
      have lo : 2^a ≤ occ false n (left p) := by
        apply Nat.le_trans u (mono _ _ ?_)
        intro t; rcases hi with rfl|rfl <;> simp [left,join,cut] <;> grind
      have up : 2^c ≤ occ false n (right false p) := w
      have side := sub q i true (by rcases hi with rfl|rfl <;> decide)
      have bot := Nat.le_trans y (sub q 1 true (by decide))
      by_cases le : 2^a ≤ 2^c
      · exact ⟨a+1,b,by omega,by rw [Nat.pow_succ]; omega,Nat.le_trans v side⟩
      · exact ⟨c+1,d,by omega,by rw [Nat.pow_succ]; omega,bot⟩
    · have l : mix p 0 1 z = true := by simp [mix,seed,show p (0::z)=false by grind]
      have r : mix p 1 2 z = true := by simp [mix,seed,show p (2::z)=false by grind]
      obtain ⟨a,b,ab,u,v⟩ := ih (pair h 0 (by decide)) l
      obtain ⟨c,d,cd,w,y⟩ := ih (pair h 1 (by decide)) r
      have lo : 2^b ≤ occ true n (left q) :=
        Nat.le_trans v (mono _ _ (by intro t; simp [left,join,cut,mix]; grind))
      have up : 2^d ≤ occ true n (right true q) :=
        Nat.le_trans y (mono _ _ (by intro t; simp [right,join,cut,mix]; grind))
      by_cases le : 2^b ≤ 2^d
      · exact ⟨a,b+1,by omega,Nat.le_trans u (sub p 0 false (by decide)),by rw [Nat.pow_succ]; omega⟩
      · exact ⟨c,d+1,by omega,Nat.le_trans w (sub p 1 false (by decide)),by rw [Nat.pow_succ]; omega⟩

end Conjecture.MinorSplit
