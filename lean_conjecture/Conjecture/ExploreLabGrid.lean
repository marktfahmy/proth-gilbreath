import Conjecture.Extremal

namespace Conjecture.ExploreLab

private theorem two (a : Nat → Nat) (t i : Nat) :
    d a (t+2) i ≤ absDiff (d a t i) (d a t (i+2)) := by
  change absDiff (absDiff (d a t i) (d a t (i+1)))
    (absDiff (d a t (i+1)) (d a t (i+2))) ≤ _
  unfold absDiff
  omega

private theorem side (x b m B : Nat) (hx : x ≤ 2*B) (hb : b ≤ B) :
    let v := absDiff (absDiff x b) (absDiff b m)
    v ≤ max (2*B) m ∧ m ≤ v + 2*B := by
  dsimp only [absDiff]
  omega

private theorem four (a : Nat → Nat) (t i B : Nat)
    (l : d a t i ≤ 2*B) (r : d a t (i+4) ≤ 2*B)
    (u : d a t (i+1) ≤ B) (v : d a t (i+3) ≤ B) :
    d a (t+4) i ≤ 2*B := by
  have hh := two a (t+2) i
  have hm := side _ _ (d a t (i+2)) B l u
  have hn := side _ _ (d a t (i+2)) B r v
  have hs : d a (t+2) (i+2) =
      absDiff (absDiff (d a t (i+4)) (d a t (i+3)))
              (absDiff (d a t (i+3)) (d a t (i+2))) := by
    change absDiff (absDiff (d a t (i+2)) (d a t (i+3)))
      (absDiff (d a t (i+3)) (d a t (i+4))) = _
    unfold absDiff
    omega
  change d a (t+4) i ≤ absDiff (d a (t+2) i) (d a (t+2) (i+2)) at hh
  rw [hs] at hh
  change d a (t+2) i ≤ max (2*B) (d a t (i+2)) ∧
    d a t (i+2) ≤ d a (t+2) i + 2*B at hm
  dsimp only at hn
  generalize absDiff (absDiff (d a t (i+4)) (d a t (i+3)))
    (absDiff (d a t (i+3)) (d a t (i+2))) = z at hn hh
  unfold absDiff at hh
  omega

private theorem alongTwo (a : Nat → Nat) (B t i : Nat)
    (ht : 2 ∣ t) (boundary : ∀ k ≤ t, 2 ∣ k → a (i+k) ≤ B) :
    d a t i ≤ B := by
  obtain ⟨n,rfl⟩ := ht
  induction n generalizing i with
  | zero => exact boundary 0 (Nat.zero_le _) (Nat.dvd_zero _)
  | succ n ih =>
    rw [Nat.mul_succ] at boundary ⊢
    have h := two a (2*n) i
    have hl := ih i (fun k fit div => boundary k (by omega) div)
    have hr := ih (i+2) (by
      intro k fit div
      rw [Nat.add_assoc]
      exact boundary (2+k) (by omega) (Nat.dvd_add (Nat.dvd_refl _) div))
    unfold absDiff at h
    omega

/-- A cone of depth divisible by four ignores one residue class entirely.
The offset-zero class may be twice as large as the odd classes. -/
theorem four_grid (a : Nat → Nat) (B t i : Nat)
    (ht : 4 ∣ t) (same : ∀ k ≤ t, 4 ∣ k → a (i+k) ≤ 2*B)
    (odd : ∀ k ≤ t, ¬ 2 ∣ k → a (i+k) ≤ B) :
    d a t i ≤ 2*B := by
  obtain ⟨n,rfl⟩ := ht
  induction n generalizing i with
  | zero => exact same 0 (Nat.zero_le _) (Nat.dvd_zero _)
  | succ n ih =>
    rw [Nat.mul_succ] at same odd ⊢
    have shifted (j : Nat) (hj : j ≤ 4) (ho : ¬ 2 ∣ j) :
        d a (4*n) (i+j) ≤ B := by
      apply alongTwo _ _ _ _ (by omega)
      intro k fit div
      rw [Nat.add_assoc]
      exact odd _ (by omega) (by omega)
    apply four _ _ _ _ _ _ (shifted 1 (by omega) (by omega)) (shifted 3 (by omega) (by omega))
    · exact ih i (fun k fit div => same k (by omega) div) (fun k fit h => odd k (by omega) h)
    · apply ih (i+4)
      · intro k fit div
        rw [Nat.add_assoc]
        exact same _ (by omega) (by omega)
      · intro k fit nodiv
        rw [Nat.add_assoc]
        exact odd _ (by omega) (by omega)

private theorem edgeL (a : Nat → Nat) (t i B : Nat)
    (cap : ∀ j, i < j → j ≤ i+t → a j ≤ B) :
    d a t i ≤ max (a i) B ∧ a i ≤ d a t i + t*B := by
  induction t with
  | zero => simp [d]; omega
  | succ t ih =>
    have hh := cone_cap a t (i+1) B (fun j l r => cap j (by omega) (by omega))
    have hp := ih (fun j l r => cap j l (by omega))
    rw [d, Nat.succ_mul]
    unfold absDiff
    omega

private theorem edgeR (a : Nat → Nat) (t i B : Nat)
    (cap : ∀ j, i ≤ j → j < i+t → a j ≤ B) :
    d a t i ≤ max (a (i+t)) B ∧ a (i+t) ≤ d a t i + t*B := by
  induction t generalizing i with
  | zero => simp [d]; omega
  | succ t ih =>
    have hh := cone_cap a t i B (fun j l r => cap j l (by omega))
    have hp := ih (i+1) (fun j l r => cap j (by omega) (by omega))
    rw [show i+1+t = i+(t+1) by omega] at hp
    rw [d, Nat.succ_mul]
    unfold absDiff
    omega

private theorem interior (a : Nat → Nat) (P i B : Nat) (hp : 2 ≤ P)
    (cap : ∀ j, i < j → j < i+P → a j ≤ B) :
    d a P i ≤ absDiff (a i) (a (i+P)) + (P-1)*B := by
  have hl := edgeL a (P-1) i B (fun j l r => cap j l (by omega))
  have hr := edgeR a (P-1) (i+1) B (fun j l r => cap j (by omega) (by omega))
  rw [show i+1+(P-1)=i+P by omega] at hr
  have hh : B ≤ (P-1)*B := Nat.le_mul_of_pos_left _ (by omega)
  conv => lhs; arg 2; rw [show P = P-1+1 by omega]
  rw [d]
  unfold absDiff
  omega

private theorem compare (a b c e : Nat) :
    absDiff (absDiff a b) (absDiff c e) ≤ absDiff a e + absDiff b c := by
  unfold absDiff
  omega

/-- A block estimate in which the central amplitude is free. At the
intermediate row only the strict interior needs a bound. -/
theorem double_block (a : Nat → Nat) (P i B H : Nat) (hp : 2 ≤ P) (hb : B ≤ H)
    (aL : a i ≤ H) (aR : a (i+(P+P)) ≤ H)
    (low : ∀ j, i < j → j < i+(P+P) → j ≠ i+P → a j ≤ B)
    (mid : ∀ j, i < j → j < i+P → d a P j ≤ B) :
    d a (P+P) i ≤ H + ((P-1)+(P-1))*B := by
  have l := (edgeL a (P-1) i B (fun j u v => low j u (by omega) (by omega))).1
  have r := (edgeR a (P-1) (i+P+1) B
    (fun j u v => low j (by omega) (by omega) (by omega))).1
  rw [show i+P+1+(P-1)=i+(P+P) by omega] at r
  have x := edgeR a (P-1) (i+1) B
    (fun j u v => low j (by omega) (by omega) (by omega))
  have y := edgeL a (P-1) (i+P) B
    (fun j u v => low j (by omega) (by omega) (by omega))
  rw [show i+1+(P-1)=i+P by omega] at x
  have hh : B ≤ (P-1)*B := Nat.le_mul_of_pos_left _ (by omega)
  have he : absDiff (d a (P-1) i) (d a (P-1) (i+P+1)) ≤ H := by
    unfold absDiff; omega
  have hm : absDiff (d a (P-1) (i+1)) (d a (P-1) (i+P)) ≤ (P-1)*B := by
    unfold absDiff; omega
  have hv : absDiff (d a P i) (d a P (i+P)) ≤ H + (P-1)*B := by
    have eq (j : Nat) : d a P j = absDiff (d a (P-1) j) (d a (P-1) (j+1)) := by
      conv => lhs; arg 2; rw [show P = P-1+1 by omega]
      rfl
    rw [eq i, eq (i+P)]
    exact Nat.le_trans (compare _ _ _ _) (Nat.add_le_add he hm)
  rw [d_restart, Nat.add_mul]
  have ht := interior (d a P) P i B hp mid
  omega

private theorem between {P i j : Nat} (div : P ∣ i) (l : i < j) (r : j < i+P) :
    ¬ P ∣ j := by
  intro h
  have hh := (Nat.dvd_add_iff_right div).mpr (show P ∣ i+(j-i) by rwa [Nat.add_sub_of_le (by omega)])
  have lo := Nat.le_of_dvd (by omega : 0 < j-i) hh
  omega

/-- All offsets except one residue class modulo 2^(w+2) start below B.
That class is unrestricted. At rows divisible by the modulus the other
classes have a polynomial bound in depth, of degree w. In particular
when the row equals the modulus the factor is quasipolynomial.
Only initial entries in the specified cone are used. -/
theorem dyadic_grid (a : Nat → Nat) (w B e t i : Nat)
    (ht : 2^(w+2) ∣ t) (off : ¬ 2^(w+2) ∣ i+e)
    (cap : ∀ j, i ≤ j → j ≤ i+t → ¬ 2^(w+2) ∣ j+e → a j ≤ B) :
    d a t i ≤ 2*B * (t+1)^w := by
  induction w generalizing t i with
  | zero =>
    rw [Nat.pow_zero, Nat.mul_one]
    change 4 ∣ t at ht
    change ¬ 4 ∣ i+e at off
    by_cases ev : 2 ∣ i+e
    · apply four_grid a B t i ht
      · intro k fit dv
        have h := cap (i+k) (by omega) (by omega) (by change ¬ 4 ∣ _; omega)
        omega
      · intro k fit dv
        exact cap (i+k) (by omega) (by omega) (by change ¬ 4 ∣ _; omega)
    · apply Nat.le_trans (alongTwo a B t i (by omega) ?_) (by omega : B ≤ 2*B)
      intro k fit dv
      exact cap (i+k) (by omega) (by omega) (by change ¬ 4 ∣ _; omega)
  | succ w ih =>
    let P := 2^(w+2)
    have pp : 2 ≤ P := Nat.le_pow (by omega)
    have eq : 2^(w+1+2) = P+P := by
      rw [show w+1+2 = w+2+1 by omega, Nat.pow_succ]
      unfold P
      omega
    rw [eq] at ht off cap
    have dd : P ∣ P+P := Nat.dvd_add (Nat.dvd_refl _) (Nat.dvd_refl _)
    obtain ⟨n, rfl⟩ := ht
    induction n generalizing i with
    | zero =>
      have h := cap i (by omega) (by omega) off
      simp only [Nat.mul_zero, d, Nat.zero_add, Nat.one_pow, Nat.mul_one]
      omega
    | succ n step =>
      rw [Nat.mul_succ] at cap ⊢
      let s := (P+P)*n
      have ds : P ∣ s := Nat.dvd_trans dd (Nat.dvd_mul_right _ _)
      let C := 2*B * (s+(P+P)+1)^w
      have mono : 2*B * (s+1)^w ≤ C :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      have useSmall (u j : Nat) (du : P ∣ u)
          (fit : i ≤ j) (hfit : j+u ≤ i+(s+(P+P))) (ho : ¬ P ∣ j+e) :
          d a u j ≤ C := by
        have h := ih u j du ho (fun k l r ne => cap k (by omega) (by omega)
          (fun hw => ne (Nat.dvd_trans dd hw)))
        exact Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      have target : 2*B * (s+(P+P)+1)^(w+1) = C * (s+(P+P)+1) := by
        rw [Nat.pow_succ, ← Nat.mul_assoc]
      change d a (s+(P+P)) i ≤ 2*B * (s+(P+P)+1)^(w+1)
      rw [target]
      by_cases hi : P ∣ i+e
      · have old (j : Nat) (fit : i ≤ j) (fit' : j ≤ i+(P+P)) (ne : ¬ P+P ∣ j+e) :
            d a s j ≤ C*(s+1) := by
          have h := step j ne (fun k l r hk => cap k (by omega) (by omega) hk)
          rw [Nat.pow_succ, ← Nat.mul_assoc] at h
          exact Nat.le_trans h (Nat.mul_le_mul_right _ mono)
        have hi' : ¬ P+P ∣ i+(P+P)+e := by
          rw [show i+(P+P)+e = i+e+(P+P) by omega]
          exact fun h => off ((Nat.dvd_add_iff_left (Nat.dvd_refl _)).mpr h)
        have low : ∀ j, i < j → j < i+(P+P) → j ≠ i+P → d a s j ≤ C := by
          intro j l r ne
          apply useSmall s j ds (by omega) (by omega)
          by_cases ab : j < i+P
          · exact between hi (by omega) (by omega)
          exact between (Nat.dvd_add hi (Nat.dvd_refl P)) (by omega) (by omega)
        have mid : ∀ j, i < j → j < i+P → d (d a s) P j ≤ C := by
          intro j l r
          rw [← d_restart]
          exact useSmall (s+P) j (Nat.dvd_add ds (Nat.dvd_refl _)) (by omega) (by omega)
            (between hi (by omega) (by omega))
        rw [d_restart]
        apply Nat.le_trans (double_block (d a s) P i C (C*(s+1)) pp
          (Nat.le_mul_of_pos_right _ (by omega)) (old i (by omega) (by omega) off)
          (old _ (by omega) (by omega) hi') low mid)
        rw [Nat.mul_comm ((P-1)+(P-1)), ← Nat.mul_add]
        exact Nat.mul_le_mul_left C (by omega)
      · apply Nat.le_trans (useSmall _ _ (Nat.dvd_add ds dd) (by omega) (by omega) hi)
        exact Nat.le_mul_of_pos_right _ (by omega)

end Conjecture.ExploreLab
