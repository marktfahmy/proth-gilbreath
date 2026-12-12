import Conjecture.Admissibility

namespace Conjecture.AdmissibleBlocks

open Admissibility Obstruction

/-- The input here indexes the odd tail itself, beginning at 3. -/
def oddHalfGaps (a : Nat → Nat) (j : Nat) : Nat := (a (j+1) - a j)/2

/-- Every prescribed finite binary offset word embeds in a single infinite
strictly increasing odd sequence omitting a residue at every prime. -/
theorem admissible_binary_offsets (N D : Nat) (hN : 0 < N) (u : Nat → Nat)
    (start : u 0 = 0) (offsets : ∀ j, u j = 0 ∨ u j = D) :
    ∃ K a, D < K ∧ a 0 = 3 ∧ (∀ j, a j % 2 = 1) ∧
      (∀ j, a j < a (j+1)) ∧ AdmissibleTail a ∧
      ∀ j, j < N → a j = 3 + 2*(K*j + u j) := by
  let K := (D+1)*euclidProduct N
  let C := K*N+D+1
  let z (n : Nat) := if n<N then K*n+u n else C*euclidProduct (n+2)
  let a (n : Nat) := 3+2*z n
  have large : D < K := by
    have := Nat.le_mul_of_pos_right (D+1) (euclidProduct_pos N)
    dsimp [K]; omega
  have hz0 : z 0=0 := by simp [z,hN,start]
  have ha0 : a 0=3 := by simp [a,hz0]
  have tailDiv (q n : Nat) (hq : 0<q) (hn : N≤n) (hqn : q≤n+2) : q ∣ z n := by
    simp only [z, ite_eq_right (Nat.not_lt.mpr hn)]
    exact Nat.dvd_mul_left_of_dvd (dvd_euclidProduct hq hqn) _
  have smallImage (q : Nat) (hq : 0<q) (hqN : q≤N) (n : Nat) :
      a n % q = 3%q ∨ a n % q = (3+2*D)%q := by
    by_cases hn : n<N
    · have hk : q ∣ K := Nat.dvd_mul_left_of_dvd (dvd_euclidProduct hq hqN) _
      have hd := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd
        (Nat.dvd_mul_right_of_dvd hk n) 2)
      have e : a n = (3+2*u n) + 2*(K*n) := by simp [a,z,hn,Nat.mul_add]; omega
      rw [e, Nat.add_mod, hd, Nat.add_zero, Nat.mod_mod]
      rcases offsets n with hu|hu <;> simp [hu]
    · left
      have hd := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd
        (tailDiv q n hq (by omega) (by omega)) 2)
      simp only [a, Nat.add_mod, hd, Nat.add_zero, Nat.mod_mod]
  have cover (q : Nat) (xs : List Nat) (size : xs.length < q)
      (hit : ∀ n, a n % q ∈ xs) :
      ∃ c, c<q ∧ ∀ n, a n % q ≠ c := by
    apply Classical.byContradiction
    intro hn
    have sub : List.range q ⊆ xs := by
      intro n mem
      have hex : ∃ i, a i % q = n := by
        apply Classical.byContradiction
        intro h
        exact hn ⟨n, List.mem_range.mp mem, fun j hj => h ⟨j,hj⟩⟩
      obtain ⟨i,rfl⟩ := hex
      apply hit
    have bad := List.Nodup.length_le_of_subset List.nodup_range sub
    simp only [List.length_range] at bad
    omega
  refine ⟨K,a,large,ha0,fun j => by simp [a,Nat.add_mod],?_,?_,?_⟩
  · intro j
    have bound : u j ≤ D := by rcases offsets j with h|h <;> omega
    have zlt : z j < z (j+1) := by
      by_cases h : j+1<N
      · simp [z,h,show j<N by omega,Nat.mul_succ]; omega
      · by_cases jh : j<N
        · have hkn := Nat.mul_le_mul_left K (Nat.le_of_lt jh)
          have ht := Nat.le_mul_of_pos_right C (euclidProduct_pos (j+1+2))
          simp [z,jh,h]; dsimp [C] at ht ⊢; omega
        · simp only [z, ite_eq_right h, ite_eq_right jh]
          apply Nat.mul_lt_mul_of_pos_left _ (by dsimp [C]; omega)
          change euclidProduct (j+2) < (j+3)*euclidProduct (j+2)
          have prod := Nat.mul_lt_mul_of_pos_right (by omega : 1<j+3) (euclidProduct_pos (j+2))
          simpa using prod
    dsimp [a]; omega
  · intro q hp
    have hq := hp.1
    by_cases htwo : q=2
    · subst q
      exact ⟨0,by decide,fun i => by simp [a,Nat.add_mod]⟩
    by_cases hqN : q≤N
    · exact cover q [3%q,(3+2*D)%q] (by simp; omega)
        (fun n => by simpa using smallImage q (by omega) hqN n)
    · let xs := (List.range (q-1)).map (fun j => a j % q)
      apply cover q xs (by simp [xs]; omega)
      intro n
      by_cases hn : n < q-1
      · exact List.mem_map.mpr ⟨n,List.mem_range.mpr hn,rfl⟩
      · have hd := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd
          (tailDiv q n (by omega) (by omega) (by omega)) 2)
        apply List.mem_map.mpr
        refine ⟨0,List.mem_range.mpr (by omega),?_⟩
        rw [ha0]; simp only [a,Nat.add_mod,hd,Nat.add_zero,Nat.mod_mod]
  · intro j hj
    simp [a,z,hj]

/-- At every positive depth an arbitrarily long genuinely two-valued block
with prescribed nonzero apex can occur in an all-prime-admissible odd tail. -/
theorem admissible_arbitrary_depth_block (r L D : Nat) (hr : 0<r) (hL : 0<L) (hD : 0<D) :
    ∃ a, a 0=3 ∧ (∀ n, a n%2=1) ∧ (∀ n, a n<a (n+1)) ∧ AdmissibleTail a ∧
      d (oddHalfGaps a) r 0 = D ∧
      ∀ i, i<L → d (oddHalfGaps a) r i = 0 ∨ d (oddHalfGaps a) r i = D := by
  let u (j : Nat) := if r<j then D else 0
  obtain ⟨K,a,_,ha,ho,hinc,hadm,vals⟩ :=
    admissible_binary_offsets (L+r+2) D (by omega) u (by simp [u])
      (by intro j; dsimp [u]; split <;> simp)
  let g (j : Nat) := if j=r then K+D else K
  have gaps (j : Nat) (hj : j<L+r+1) : oddHalfGaps a j = g j := by
    simp only [oddHalfGaps, vals (j+1) (by omega), vals j (by omega), Nat.mul_succ, g, u]
    by_cases a₁ : r<j+1 <;> by_cases a₂ : r<j <;> by_cases a₃ : j=r <;> simp [a₁,a₂,a₃] <;> omega
  have binary (t i : Nat) : d g (t+1) i = 0 ∨ d g (t+1) i = D := by
    induction t generalizing i with
    | zero =>
      simp only [d,g,absDiff]
      by_cases h : i=r <;> by_cases k : i+1=r <;> simp [h,k] <;> omega
    | succ t ih =>
      change absDiff (d g (t+1) i) (d g (t+1) (i+1)) = 0 ∨ absDiff (d g (t+1) i) (d g (t+1) (i+1)) = D
      rcases ih i with h|h <;> rcases ih (i+1) with h'|h' <;> simp [h,h',absDiff]
  have eq (i : Nat) (hi : i<L) : d (oddHalfGaps a) r i = d g r i :=
    triangle_congr r i (fun j _ hj => gaps j (by omega))
  refine ⟨a,ha,ho,hinc,hadm,?_,?_⟩
  · rw [eq 0 hL]
    obtain ⟨t,rt⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
    rw [rt, constant_prefix_edge (a:=g) t 0 K (by
      intro j _ hj; simp [g,show j≠r by omega])]
    simp [g,rt,absDiff]
  · intro i hi
    rw [eq i hi]
    obtain ⟨t,rt⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
    rw [rt]; exact binary t i

/-- The first difference of the half-gaps may be constantly any prescribed
positive amplitude. Consequently arbitrarily long zero blocks occur one
row later even with this nonconstant initial half-gap pattern. -/
theorem admissible_constant_first_difference (L D : Nat) (hD : 0<D) :
    ∃ a, a 0=3 ∧ (∀ n, a n%2=1) ∧ (∀ n, a n<a (n+1)) ∧ AdmissibleTail a ∧
      (∀ i, i<L+1 → d (oddHalfGaps a) 1 i = D) ∧
      (∀ i, i<L → d (oddHalfGaps a) 2 i = 0) := by
  let u (j : Nat) := if j%4<2 then 0 else D
  obtain ⟨K,a,large,ha,ho,hinc,hadm,vals⟩ :=
    admissible_binary_offsets (L+4) D (by omega) u (by simp [u])
      (by intro j; dsimp [u]; split <;> simp)
  have th (i : Nat) (hi : i<L+1) : d (oddHalfGaps a) 1 i = D := by
    change absDiff (oddHalfGaps a i) (oddHalfGaps a (i+1))=D
    simp only [absDiff, oddHalfGaps, vals i (by omega), vals (i+1) (by omega),
      vals (i+1+1) (by omega), Nat.mul_succ, u]
    by_cases a₁ : i%4<2 <;> by_cases a₂ : (i+1)%4<2 <;> by_cases a₃ : (i+1+1)%4<2 <;> simp only [a₁,a₂,a₃,ite_true,ite_false] <;> omega
  refine ⟨a,ha,ho,hinc,hadm,th,?_⟩
  intro i hi
  change absDiff (d (oddHalfGaps a) 1 i) (d (oddHalfGaps a) 1 (i+1))=0
  simp [th i (by omega),th (i+1) (by omega),absDiff]

end Conjecture.AdmissibleBlocks
