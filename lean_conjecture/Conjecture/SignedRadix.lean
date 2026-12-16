import Std
namespace Conjecture.SignedRadix

def scale : Nat → Int
  | 0 => 1
  | n+1 => 2 * scale n

def value (s : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => scale n * s 0 + value (fun i => s (i+1)) n

theorem scale_pos (n : Nat) : 0 < scale n := by
  induction n with
  | zero => simp [scale]
  | succ n ih => simp only [scale]; omega

theorem value_bounds (s : Nat → Int) (n : Nat)
    (hs : ∀ i, i < n → -1 ≤ s i ∧ s i ≤ 1) :
    -(scale n - 1) ≤ value s n ∧ value s n ≤ scale n - 1 := by
  induction n generalizing s with
  | zero => simp [scale,value]
  | succ n ih =>
    have ht := ih (fun i => s (i+1)) (by intro i hi; exact hs (i+1) (by omega))
    have h := hs 0 (by omega)
    have hc : s 0 = -1 ∨ s 0 = 0 ∨ s 0 = 1 := by omega
    simp only [value,scale]
    rcases hc with hc | hc | hc <;> rw [hc] <;> simp only [Int.mul_neg,Int.mul_one,Int.mul_zero] <;> omega

theorem leading_positive (s : Nat → Int) (n : Nat) (h : s 0 = 1)
    (hs : ∀ i, i < n → -1 ≤ s (i+1) ∧ s (i+1) ≤ 1) :
    0 < value s (n+1) := by
  have ht := value_bounds (fun i => s (i+1)) n hs
  simp only [value,h,Int.mul_one]
  omega

theorem leading_negative (s : Nat → Int) (n : Nat) (h : s 0 = -1)
    (hs : ∀ i, i < n → -1 ≤ s (i+1) ∧ s (i+1) ≤ 1) :
    value s (n+1) < 0 := by
  have ht := value_bounds (fun i => s (i+1)) n hs
  simp only [value,h,Int.mul_neg,Int.mul_one]
  omega

theorem nonzero_leading_sign (s : Nat → Int) (n : Nat)
    (h : s 0 ≠ 0) (hs : ∀ i, i < n+1 → -1 ≤ s i ∧ s i ≤ 1) :
    (0 < value s (n+1) ↔ s 0 = 1) ∧
    (value s (n+1) < 0 ↔ s 0 = -1) := by
  have hc := hs 0 (by omega)
  have ht : ∀ i, i < n → -1 ≤ s (i+1) ∧ s (i+1) ≤ 1 := by
    intro i hi; exact hs (i+1) (by omega)
  have hd : s 0 = -1 ∨ s 0 = 1 := by omega
  rcases hd with hd | hd
  · have hn := leading_negative s n hd ht
    omega
  · have hp := leading_positive s n hd ht
    omega

theorem wrap_leading (s : Nat → Int) (n : Nat) (h : s 0 = -1) :
    scale n + value (fun i => s (i+1)) n = value s (n+1) + scale (n+1) := by
  simp only [value,scale,h,Int.mul_neg,Int.mul_one]
  omega

theorem wrap_in_interval (s : Nat → Int) (n : Nat)
    (hs : ∀ i, i < n → -1 ≤ s (i+1) ∧ s (i+1) ≤ 1) :
    0 < scale n + value (fun i => s (i+1)) n ∧
      scale n + value (fun i => s (i+1)) n < scale (n+1) := by
  have ht := value_bounds (fun i => s (i+1)) n hs
  simp only [scale]
  omega

theorem interval_mod_unique (p x y : Int) (_hp : 0 < p)
    (hx : 0 ≤ x ∧ x < p) (hy : 0 ≤ y ∧ y < p)
    (h : x % p = y % p) : x = y := by
  have hm₀ : x % p = x := Int.emod_eq_of_lt hx.1 hx.2
  have hm₁ : y % p = y := Int.emod_eq_of_lt hy.1 hy.2
  omega
def drop (s : Nat → Int) : Nat → Nat → Int
  | 0 => s
  | r+1 => drop (fun i => s (i+1)) r

theorem drop_apply (s : Nat → Int) (r i : Nat) : drop s r i = s (r+i) := by
  induction r generalizing s with
  | zero => simp [drop]
  | succ r ih =>
    simp only [drop,ih]
    congr 1
    omega

theorem zero_prefix (s : Nat → Int) (r n : Nat)
    (hz : ∀ i, i < r → s i = 0) : value s (r+n) = value (drop s r) n := by
  induction r generalizing s with
  | zero => simp [drop]
  | succ r ih =>
    rw [show r+1+n=(r+n)+1 by omega]
    simp only [value,hz 0 (by omega),Int.mul_zero,Int.zero_add,drop]
    apply ih
    intro i hi
    exact hz (i+1) (by omega)

theorem first_active_sign (s : Nat → Int) (r n : Nat)
    (hz : ∀ i, i < r → s i = 0) (hr : s r ≠ 0)
    (hs : ∀ i, i < n+1 → -1 ≤ s (r+i) ∧ s (r+i) ≤ 1) :
    (0 < value s (r+(n+1)) ↔ s r = 1) ∧
    (value s (r+(n+1)) < 0 ↔ s r = -1) := by
  rw [zero_prefix s r (n+1) hz]
  have hd : drop s r 0 ≠ 0 := by simpa [drop_apply] using hr
  have hb : ∀ i, i < n+1 → -1 ≤ drop s r i ∧ drop s r i ≤ 1 := by
    intro i hi
    simpa only [drop_apply] using hs i hi
  have ht := nonzero_leading_sign (drop s r) n hd hb
  simpa only [drop_apply,Nat.add_zero] using ht

theorem wrapped_tail_negative (n x tail : Int) (hn : 0 < n)
    (hx : 0 < x ∧ x < n) (ht : -(n-1) ≤ tail ∧ tail ≤ n-1)
    (hmod : (n+tail) % (2*n) = x % (2*n)) : tail < 0 := by
  have he := interval_mod_unique (2*n) (n+tail) x (by omega) (by omega) (by omega) hmod
  omega

theorem unwrapped_tail_positive (n x tail : Int) (hn : 0 < n)
    (hx : 0 < x ∧ x < n) (ht : -(n-1) ≤ tail ∧ tail ≤ n-1)
    (hmod : tail % (2*n) = x % (2*n)) : tail > 0 := by
  by_cases h : tail > 0
  · exact h
  · have hl : 0 ≤ tail + 2*n ∧ tail+2*n ≤ 2*n := by omega
    have hm : (tail+2*n) % (2*n) = tail % (2*n) := by simp
    have hb : tail < 0 := by
      by_cases hh : tail < 0
      · exact hh
      · have hz : tail=0 := by omega
        rw [hz] at hmod
        have hxmod : x % (2*n) = x := Int.emod_eq_of_lt (by omega) (by omega)
        rw [hxmod] at hmod
        simp only [Int.zero_emod] at hmod
        omega
    have he := interval_mod_unique (2*n) (tail+2*n) x (by omega) (by omega) (by omega) (by omega)
    omega

theorem scale_add (n k : Nat) : scale (n+k) = scale n * scale k := by
  induction n with
  | zero => simp [scale]
  | succ n ih =>
    rw [show n+1+k=(n+k)+1 by omega]
    simp only [scale,ih,Int.mul_assoc]

theorem value_split (s : Nat → Int) (n k : Nat) :
    value s (n+k) = scale k * value s n + value (drop s n) k := by
  induction n generalizing s with
  | zero => simp [value,drop]
  | succ n ih =>
    rw [show n+1+k=(n+k)+1 by omega]
    simp only [value,ih,drop,scale_add]
    simp only [Int.mul_add,Int.mul_comm,Int.mul_left_comm,Int.add_assoc]

theorem truncation_bounds (s : Nat → Int) (n k : Nat)
    (hs : ∀ i, i < k → -1 ≤ s (n+i) ∧ s (n+i) ≤ 1) :
    -(scale k - 1) ≤ value s (n+k) - scale k * value s n ∧
      value s (n+k) - scale k * value s n ≤ scale k - 1 := by
  have ht := value_bounds (drop s n) k (by
    intro i hi
    simpa only [drop_apply] using hs i hi)
  rw [value_split]
  omega

theorem early_active_of_large (s : Nat → Int) (h k : Nat)
    (hs : ∀ i, i < k → -1 ≤ s (h+i) ∧ s (h+i) ≤ 1)
    (hm : scale k ≤ value s (h+k) ∨ value s (h+k) ≤ -scale k) :
    ∃ i, i < h ∧ s i ≠ 0 := by
  classical
  by_cases he : ∃ i, i < h ∧ s i ≠ 0
  · exact he
  · have hz : ∀ i, i < h → s i = 0 := by
      intro i hi
      by_cases hd : s i = 0
      · exact hd
      · exact False.elim (he ⟨i,hi,hd⟩)
    have hb := value_bounds (drop s h) k (by
      intro i hi
      simpa only [drop_apply] using hs i hi)
    rw [zero_prefix s h k hz] at hm
    omega

end Conjecture.SignedRadix
