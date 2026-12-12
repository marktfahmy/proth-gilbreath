import Conjecture.RootLyapunov

namespace Conjecture.ShortWindowRoot

/-- All prime ranks whose primes lie in [x-h,x) are covered by [a,b). -/
def Covers (x h a b : Nat) : Prop :=
  ∀ i, nthPrime i < x → x ≤ nthPrime i + h → a ≤ i ∧ i < b

/-- Integer lower estimate obtained from a prime minorant. The error
is measured at scale z, whereas the interval has length h. -/
def WindowEstimate : Prop :=
  ∀ A : Nat, ∃ X : Nat, ∀ x : Nat, X ≤ x →
    ∀ z h : Nat, z ≤ x → x ^ 21 ≤ z ^ 40 → h ≤ z → 2 * h ≤ x →
    ∀ a b, a ≤ b → Covers x h a b →
      h * x.log2 ^ A ≤ z + (b - a) * x.log2 ^ (A + 2)

private theorem past_exp (D m : Nat) (hm : 2 * D + 4 ≤ m) :
    (m + 1) * D ≤ 2 ^ m := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction t with
  | zero =>
    have ha : 2 * D + 4 + 0 + 1 ≤ 2 ^ (D + 4) := by
      rw [Nat.pow_add]
      have : D < 2 ^ D := Nat.lt_two_pow_self
      omega
    calc
      _ ≤ 2 ^ (D + 4) * 2 ^ D :=
        Nat.mul_le_mul ha (Nat.le_of_lt Nat.lt_two_pow_self)
      _ = _ := by rw [← Nat.pow_add]; congr 1; omega
  | succ t ih =>
    have hD : D ≤ 2 ^ (2 * D + 4 + t) :=
      Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
        (Nat.pow_le_pow_right (by decide) (by omega : D ≤ 2 * D + 4 + t))
    rw [← Nat.add_assoc, Nat.pow_succ, Nat.add_mul, Nat.one_mul]
    omega

private theorem logpow_small (D k : Nat) (hk : k ≠ 0)
    (h : 2 ^ (2 * D + 4) ≤ k.log2) : k.log2 ^ D ≤ k := by
  have hpos : k.log2 ≠ 0 := by have := Nat.two_pow_pos (2 * D + 4); omega
  have hm := (Nat.le_log2 hpos).mpr h
  calc
    _ ≤ (2 ^ (k.log2.log2 + 1)) ^ D := Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_log2_self) D
    _ = 2 ^ ((k.log2.log2 + 1) * D) := (Nat.pow_mul ..).symm
    _ ≤ 2 ^ k.log2 := Nat.pow_le_pow_right (by decide)
      (Nat.le_trans (past_exp D _ hm) (Nat.log2_self_le hpos))
    _ ≤ k := Nat.log2_self_le hk

private theorem short_gap {x L A H : Nat} (hL : 2 ≤ L) (hh : 2 * H ≤ x)
    (he : ∀ z, z ≤ x → x ^ 21 ≤ z ^ 40 → H ≤ z → H * L ^ (A + 1) ≤ z) :
    (H * L ^ A) ^ 40 ≤ x ^ 21 := by
  by_cases hH : H = 0
  · simp [hH]
  have hp : 0 < H * L ^ A := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hpow : H ≤ H * L ^ A := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  have hlt : H * L ^ A < H * L ^ (A + 1) := by
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    have := Nat.mul_le_mul_left (H * L ^ A) hL
    omega
  have hx : H * L ^ (A + 1) ≤ x :=
    he x (Nat.le_refl _) (Nat.pow_le_pow_right (by omega) (by decide)) (by omega)
  apply Nat.le_of_not_gt
  intro h
  have := he (H * L ^ A) (by omega) (Nat.le_of_lt h) hpow
  omega

private theorem rank_control {x L A k : Nat} (hL : 8 ≤ L) (hx : 8 ≤ x)
    (he : x / 2 * L ^ (A + 1) ≤ x + k * L ^ (A + 1 + 2)) :
    x ≤ k * L ^ 3 := by
  have hl : 8 ≤ L ^ (A + 1) := Nat.le_trans hL (Nat.le_pow (by omega))
  have hb : x * 8 ≤ x * L ^ (A + 1) := Nat.mul_le_mul_left _ hl
  have hc : x ≤ 3 * (x / 2) := by omega
  have hc' := Nat.mul_le_mul_right (L ^ (A + 1)) hc
  rw [Nat.mul_assoc] at hc'
  rw [Nat.pow_add L (A + 1) 2, Nat.mul_comm (L ^ (A + 1)), ← Nat.mul_assoc] at he
  have hd : x ≤ k * L ^ 2 * 8 := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < L ^ (A + 1))
    rw [Nat.mul_assoc (k * L ^ 2), Nat.mul_comm 8, ← Nat.mul_assoc]
    omega
  rw [show 3 = 2 + 1 from rfl, Nat.pow_succ, ← Nat.mul_assoc]
  exact Nat.le_trans hd (Nat.mul_le_mul_left _ hL)

private theorem absorb {g x L k B : Nat} (hm : 8 ≤ L) (hg : 2 ≤ g)
    (hscale : 3 * 3 ^ B ≤ L) (hlog : k.log2 ≤ 3 * L)
    (hsmall : (g / 2 * L ^ (B + 3)) ^ 40 ≤ x ^ 21)
    (hrank : x ≤ k * L ^ 3) :
    (g * k.log2 ^ B) ^ 40 ≤ k ^ 21 := by
  have hcost : g * k.log2 ^ B * L ^ 2 ≤ g / 2 * L ^ (B + 3) := by
    calc
      _ ≤ g / 2 * 3 * (3 * L) ^ B * L ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hlog _))
      _ = g / 2 * (3 * 3 ^ B) * L ^ B * L ^ 2 := by
        rw [Nat.mul_pow]; simp only [Nat.mul_assoc]
      _ ≤ g / 2 * L * L ^ B * L ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hscale))
      _ = _ := by
        rw [Nat.pow_add L B 3, show L ^ 3 = L * L ^ 2 by rw [Nat.pow_succ, Nat.mul_comm]]
        rw [Nat.mul_assoc (g / 2) L, Nat.mul_comm L (L ^ B)]
        simp only [Nat.mul_assoc]
  have hcomp := Nat.le_trans (Nat.pow_le_pow_left hcost 40)
      (Nat.le_trans hsmall (Nat.pow_le_pow_left hrank 21))
  rw [Nat.mul_pow, Nat.mul_pow k, ← Nat.pow_mul, ← Nat.pow_mul] at hcomp
  apply Nat.le_of_mul_le_mul_right _ (by exact Nat.pow_pos (by omega : 0 < L) : 0 < L ^ (2 * 40))
  exact Nat.le_trans hcomp (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide)))

private theorem endpoint_scale {k x : Nat} (hx : 2 ≤ x) (hk : k ≤ x ^ 2) :
    k.log2 ≤ 3 * x.log2 := by
  have hpos : 1 ≤ x.log2 := (Nat.le_log2 (by omega)).mpr hx
  by_cases hz : k = 0
  · simp [hz]
  have hl := Nat.lt_of_le_of_lt hk
    (Nat.pow_lt_pow_left (Nat.lt_log2_self (n := x)) (by decide : 2 ≠ 0))
  rw [← Nat.pow_mul] at hl
  have := (Nat.log2_lt hz).mpr hl
  omega

/-- The estimates hold simultaneously for every gap in the prefix.
Early endpoints use the unused power 21 - 40/2 = 1. -/
theorem prefix_gap_saving (win : WindowEstimate) (B : Nat) :
    ∃ K, ∀ k, K ≤ k → ∀ i, i < k →
      ((nthPrime (i + 1) - nthPrime i) * k.log2 ^ B) ^ 40 ≤ k ^ 21 := by
  obtain ⟨X, he⟩ := win (B + 3 + 1)
  let N := X + 8 + 3 * 3 ^ B
  let M := 2 ^ N
  refine ⟨M ^ 2 + 2 ^ (2 ^ (2 * (B * 40) + 4)), ?_⟩
  intro k hk i hi
  let x := nthPrime (i + 1)
  let g := x - nthPrime i
  have hx : 2 ≤ x := (nthPrime_prime _).1
  change (g * k.log2 ^ B) ^ 40 ≤ k ^ 21
  have ht : k.log2 ^ (B * 40) ≤ k :=
    logpow_small _ k (by omega) ((Nat.le_log2 (by omega)).mpr (by omega))
  by_cases hlow : x ^ 2 ≤ k ∨ g ≤ 1
  · have hb : g ^ 2 ≤ k := by
      rcases hlow with h | h
      · exact Nat.le_trans (Nat.pow_le_pow_left (by unfold g; omega : g ≤ x) 2) h
      · exact Nat.le_trans (Nat.pow_le_pow_left h 2) (by simp; omega)
    rw [Nat.mul_pow, ← Nat.pow_mul, show 40 = 2 * 20 from rfl, Nat.pow_mul g,
      show 21 = 20 + 1 from rfl, Nat.pow_succ k]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hb 20) ht
  have hxk : k ≤ x ^ 2 := by omega
  have hg : 2 ≤ g := by omega
  have hM : M ≤ x := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (Nat.le_trans (Nat.le_trans (Nat.le_add_right ..) hk) hxk)
  have hN : N ≤ x.log2 := (Nat.le_log2 (by omega)).mpr hM
  have hh : X ≤ x ∧ 8 ≤ x ∧ 8 ≤ x.log2 ∧ 3 * 3 ^ B ≤ x.log2 := by
    have := Nat.log2_le_self x
    unfold N at hN
    omega
  have hwin := he x hh.1
  have hhalf : 2 * (g / 2) ≤ x := by unfold g; omega
  have hnone : Covers x (g / 2) 0 0 := by
    intro j hj heq
    have hj' : j ≤ i := by
      apply Nat.le_of_not_gt
      intro h
      rcases Nat.eq_or_lt_of_le (show i + 1 ≤ j by omega) with e | e
      · subst j; exact Nat.lt_irrefl _ hj
      · exact (Nat.not_le_of_gt hj) (Nat.le_of_lt (nthPrime_strict e))
    have ht' : nthPrime j ≤ nthPrime i := by
      rcases Nat.eq_or_lt_of_le hj' with e | e
      · exact Nat.le_of_eq (congrArg nthPrime e)
      · exact Nat.le_of_lt (nthPrime_strict e)
    unfold g at heq hg
    omega
  have hshort : (g / 2 * x.log2 ^ (B + 3)) ^ 40 ≤ x ^ 21 := by
    apply short_gap (by omega) hhalf
    intro z hz hz' hf
    simpa only [Nat.sub_self, Nat.zero_mul, Nat.add_zero] using
      hwin z _ hz hz' hf hhalf 0 0 (by decide) hnone
  have hall : Covers x (x / 2) 0 k := by
    intro j hj _
    refine ⟨Nat.zero_le _, Nat.lt_of_not_ge ?_⟩
    intro hjk
    rcases Nat.eq_or_lt_of_le (show i + 1 ≤ j by omega) with e | e
    · subst j; exact Nat.lt_irrefl _ hj
    · exact (Nat.not_le_of_gt hj) (Nat.le_of_lt (nthPrime_strict e))
  have hl := hwin x (x / 2) (by omega) (Nat.pow_le_pow_right (by omega) (by decide))
    (by omega) (by omega) 0 k (Nat.zero_le _) hall
  exact absorb hh.2.2.1 hg hh.2.2.2 (endpoint_scale hx hxk) hshort
    (rank_control hh.2.2.1 hh.2.1 hl)

/-- For any fixed logarithmic power the bound covers the entire prefix
triangle above the raw primes, including the full left root at depth k. -/
theorem triangle_saving (win : WindowEstimate) (B : Nat) :
    ∃ K, ∀ k, K ≤ k → ∀ r i, 0 < r → i + r ≤ k →
      (d nthPrime r i * k.log2 ^ B) ^ 40 ≤ k ^ 21 := by
  obtain ⟨K, hK⟩ := prefix_gap_saving win B
  refine ⟨K, ?_⟩
  rintro k hk (_ | s) i hr hi
  · omega
  rw [show s + 1 = 1 + s by omega, d_restart]
  obtain ⟨j, c, path, hj⟩ := exists_surviving_path (d nthPrime 1) s i
  have hb := (path_endpoint path).2
  have hgap := hK k hk j (by omega)
  have he : d nthPrime 1 j = nthPrime (j + 1) - nthPrime j := by
    change absDiff (nthPrime j) (nthPrime (j + 1)) = _
    have := nthPrime_lt_succ j
    unfold absDiff
    omega
  rw [he] at hj
  exact Nat.le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _
    (Nat.le_trans (Nat.le_add_right ..) hj)) 40) hgap

end Conjecture.ShortWindowRoot
