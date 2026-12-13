import Conjecture.RootContent

namespace Conjecture.RunBirth

private theorem same (q x y : Nat) (hd : q ∣ absDiff x y) : x % q = y % q := by
  unfold absDiff at hd
  rcases Nat.le_total x y with le|le
  · rw [Nat.sub_eq_zero_of_le le,Nat.zero_add] at hd
    obtain ⟨k,eq⟩ := hd
    rw [show y=x+q*k by omega]
    simp
  · rw [Nat.sub_eq_zero_of_le le,Nat.add_zero] at hd
    obtain ⟨k,eq⟩ := hd
    rw [show x=y+q*k by omega]
    simp

/-- Divisible rows either reach the input or start above a strictly positive
row of one nonzero residue. All extra columns from descent are retained. -/
theorem birth (a : Nat → Nat) (q i r m : Nat)
    (top : ∀ j, j ≤ m → q ∣ d a r (i+j)) :
    (∀ j, j ≤ m+r → q ∣ a (i+j)) ∨
    ∃ b, b < r ∧ ¬q ∣ d a b i ∧
      ∀ j, j ≤ m+r-b → 0 < d a b (i+j) ∧ d a b (i+j)%q = d a b i%q := by
  induction r generalizing m with
  | zero => exact Or.inl top
  | succ r ih =>
    have eq (j : Nat) (hj : j ≤ m+1) : d a r (i+j)%q = d a r i%q := by
      induction j with
      | zero => rfl
      | succ j prev =>
        have s := same q _ _ (show q ∣ absDiff (d a r (i+j)) (d a r (i+j+1)) from top j (by omega))
        rw [← Nat.add_assoc, ← s, prev (by omega)]
    by_cases h : q ∣ d a r i
    · have ok (j : Nat) (hj : j ≤ m+1) : q ∣ d a r (i+j) :=
        Nat.dvd_of_mod_eq_zero ((eq j hj).trans (Nat.mod_eq_zero_of_dvd h))
      rw [show m+(r+1)=m+1+r by omega]
      rcases ih (m+1) ok with raw|⟨b,lt,h0,h1⟩
      · exact Or.inl raw
      · exact Or.inr ⟨b,by omega,h0,h1⟩
    right
    refine ⟨r,by omega,h,fun j hj => ⟨?_,eq j (by omega)⟩⟩
    apply Nat.pos_of_ne_zero
    intro z
    exact h (Nat.dvd_of_mod_eq_zero (by rw [← eq j (by omega),z,Nat.zero_mod]))

/-- Convert successive divisible times into a horizontal block of the same size. -/
theorem horizontal (a : Nat → Nat) (q i r m : Nat)
    (run : ∀ j, j ≤ m → q ∣ d a (r+j) i) :
    ∀ k, k ≤ m → q ∣ d a r (i+k) := by
  have aux (k : Nat) : ∀ j, j+k ≤ m → q ∣ d a (r+j) (i+k) := by
    induction k with
    | zero => exact run
    | succ k prev =>
      intro j hj
      have h := prev (j+1) (by omega)
      rw [← Nat.add_assoc] at h
      have s := same q _ _ (show q ∣ absDiff (d a (r+j) (i+k)) (d a (r+j) (i+k+1)) from h)
      apply Nat.dvd_of_mod_eq_zero
      rw [← Nat.add_assoc, ← s]
      exact Nat.mod_eq_zero_of_dvd (prev j (by omega))
  exact fun k hk => aux k 0 (by omega)

/-- In the full prime array, a run at column zero always has a positive
precursor in the half array. The shift t-b counts its extra width. -/
theorem prime_prefix (q t m : Nat) (big : 3 ≤ q)
    (run : ∀ j, j ≤ m → q ∣ RootContent.fullRoot (t+j)) :
    ∃ b, 2 ≤ b ∧ b < t ∧ ∀ j, j < m+(t-b) → 0 < h b j := by
  have hor := horizontal (d nthPrime 1) q 0 t m (by
    intro j hj
    rw [← d_restart, Nat.add_comm 1]
    exact run j hj)
  have small (b : Nat) (hb : b ≤ 2) : RootContent.fullRoot b = 1 := by
    have zer : RootContent.fullRoot 0 = 1 := prime_left_one
    have succ (k : Nat) : RootContent.fullRoot (k+1) = absDiff (RootContent.fullRoot k) (2*h k 0) :=
      prime_left_step k
    have one : RootContent.fullRoot 1 = 1 := by
      rw [succ 0, zer, show h 0 0 = 1 from first_half_gaps.1]; rfl
    have two : RootContent.fullRoot 2 = 1 := by
      have d1 : h 1 0 = 0 := by
        change absDiff (h1 0) (h1 1) = 0
        rw [first_half_gaps.1,first_half_gaps.2.1]; rfl
      rw [succ 1,one,d1]; rfl
    rcases (show b=0 ∨ b=1 ∨ b=2 by omega) with e|e|e
    · exact e ▸ zer
    · exact e ▸ one
    · exact e ▸ two
  have lt : 2 < t := by
    apply Nat.lt_of_not_ge
    intro le
    have dvd := run 0 (by omega)
    rw [Nat.add_zero, small t le] at dvd
    have := Nat.le_of_dvd (by decide : 0 < 1) dvd
    omega
  rcases birth (d nthPrime 1) q 0 t m hor with raw|⟨b,bt,_,base⟩
  · have h := raw 0 (by omega)
    rw [Nat.zero_add, prime_left_one] at h
    have := Nat.le_of_dvd (by decide : 0 < 1) h
    omega
  have conv (k : Nat) : d (d nthPrime 1) b k = d nthPrime (b+1) k := by
    rw [← d_restart,Nat.add_comm 1]
  have ge : 2 ≤ b := by
    apply Nat.le_of_not_gt
    intro low
    have e := (base 1 (by omega)).2
    rw [Nat.zero_add, conv,conv] at e
    have step := prime_left_step b
    change RootContent.fullRoot (b+1)=absDiff (RootContent.fullRoot b) (2*h b 0) at step
    rw [small (b+1) (by omega), small b (by omega)] at step
    have e1 : d nthPrime (b+1) 0 = 1 := small b (by omega)
    rw [e1, Nat.mod_eq_of_lt (show 1 < q by omega),show d nthPrime (b+1) 1=2*h b 0 from prime_tail_half b 0] at e
    unfold absDiff at step
    rw [Nat.mod_eq_of_lt (by omega)] at e
    omega
  refine ⟨b,ge,bt,?_⟩
  intro j hj
  have p := (base (j+1) (by omega)).1
  rw [Nat.zero_add,conv,prime_tail_half] at p
  omega

/-- One and two levels before a flat, signs disappear modulo twice the level. -/
theorem predecessor (x y z c : Nat)
    (l : absDiff x y = c) (r : absDiff y z = c) :
    (x+c)%(2*c) = y%(2*c) ∧ x%(2*c) = z%(2*c) := by
  have step (u v : Nat) (h : absDiff u v = c) : (u+c)%(2*c)=v%(2*c) := by
    unfold absDiff at h
    rcases Nat.le_total u v with d|d
    · rw [show u+c=v by omega]
    · rw [show u+c=v+2*c by omega,Nat.add_mod_right]
  refine ⟨step x y l, ?_⟩
  rw [← step y z r,Nat.add_mod y,← step x y l,← Nat.add_mod,
    show x+c+c=x+2*c by omega,Nat.add_mod_right]

end Conjecture.RunBirth
