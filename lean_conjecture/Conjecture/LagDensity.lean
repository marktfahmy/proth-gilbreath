import Conjecture.SparseOrigins

namespace Conjecture.LagDensity
open RootLyapunov GreedyFootprint EastCompression SparseOrigins

/-- Lag is the number of stationary steps when travelling from the
selected source to the root. -/
def lag (a : Nat → Nat) (s : Nat) := s - leaf a s 0

def near (a : Nat → Nat) (V s : Nat) :=
  if 0 < d a s 0 ∧ lag a s ≤ V then 1 else 0

private theorem trace {a : Nat → Nat} {B M s V : Nat} (hot : 0 < d a s 0)
    (short : lag a s ≤ V) (fit : M*B ≤ s) :
    ∃ p, Chain a p B M (leaf a s 0) ∧ total (mixed p B) M ≤ V := by
  let p := fun k => column a s 0 (k*B)
  have step (k : Nat) (l : k < M) : p k = leaf (d a (k*B)) B (p (k+1)) := by
    unfold p
    rw [Nat.succ_mul]
    apply restart
    rw [← Nat.succ_mul]
    exact Nat.le_trans (Nat.mul_le_mul_right B l) fit
  have base : p 0 = leaf a s 0 := by unfold p; rw [Nat.zero_mul]; rfl
  refine ⟨p, ⟨base,?_,step⟩,?_⟩
  · have e := (leaf_bounds (d a (M*B)) (s-M*B) 0).2.2
    rw [← d_restart,Nat.add_sub_of_le fit] at e
    exact Nat.lt_of_lt_of_le hot e
  have endpt : p M ≤ s-M*B := by simpa [p,column] using (leaf_bounds (d a (M*B)) (s-M*B) 0).2.1
  have drop (k : Nat) (h : k ≤ M) :
      total (mixed p B) k + p 0 ≤ p k + k*B := by
    induction k with
    | zero => simp [total,sumRange]
    | succ k ih =>
      have prev := ih (by omega)
      have u := (leaf_bounds (d a (k*B)) B (p (k+1))).2.1
      rw [← step k h] at u
      unfold total at *
      rw [sumRange,Nat.zero_add,Nat.succ_mul]
      by_cases eq : p k = p (k+1)+B
      · have : mixed p B k = 0 := ite_eq_left (.inr eq)
        omega
      have : mixed p B k ≤ 1 := by unfold mixed; split <;> omega
      omega
  have cost := drop M (by omega)
  unfold lag at short
  omega

/-- A single selected source can only feed V+1 rows of lag at most V. -/
theorem census (a : Nat → Nat) (B M N V : Nat) (hb : 0 < B) :
    ∃ m, total (near a V) N ≤ M*B+(V+1)*m ∧
      M*m ≤ V*m + total a N + M*(2*(N/B+1)) := by
  classical
  let rel := fun s j => M*B ≤ s ∧ 0 < near a V s ∧ leaf a s 0=j
  let w := fun j => if ∃ s, rel s j then 1 else 0
  let late := fun s => if M*B ≤ s then near a V s else 0
  have ones (j : Nat) (_ : j<N) : w j ≤ 1 := by unfold w; split <;> omega
  have orig (j : Nat) : ∃ p, 0 < w j → Chain a p B M j ∧ total (mixed p B) M ≤ V := by
    by_cases h : ∃ s, rel s j
    · obtain ⟨s,b,p,rfl⟩ := h
      have hot : 0 < d a s 0 ∧ lag a s ≤ V := by
        unfold near at p
        split at p <;> first | assumption | omega
      obtain ⟨p',ok⟩ := trace hot.1 hot.2 b
      exact ⟨p', fun _ => ok⟩
    exact ⟨fun _ => 0, by simp [w,h]⟩
  refine ⟨total w N,?_,sparse (p:=fun j => Classical.choose (orig j)) hb ones
    (fun j _ => Classical.choose_spec (orig j))⟩
  have early (k : Nat) :
      total (near a V) k ≤ min k (M*B) + total late k := by
    induction k with
    | zero => simp [total,sumRange]
    | succ k ih =>
      unfold total at *
      rw [sumRange,sumRange,Nat.zero_add]
      have u : near a V k ≤ 1 := by unfold near; split <;> omega
      have eq : late k = if M*B ≤ k then near a V k else 0 := rfl
      split at eq <;> omega
  apply Nat.le_trans (early N)
  apply Nat.add_le_add (Nat.min_le_right ..)
  rw [← scale]
  apply Persistence.cover _ _ _ _ _ _ rel
  · intro x _ _
    unfold late near
    split
    · split <;> omega
    omega
  · intro x _ h f
    have lo := (leaf_bounds a x 0).2.1
    refine ⟨leaf a x 0,by omega,by omega,?_,?_,rfl⟩
    all_goals unfold late at f; split at f <;> omega
  · intro y _ _ x z _ _ _ _ _ hx hz
    have e : w y=1 := ite_eq_left (Exists.intro z hz)
    have a1 := (leaf_bounds a x 0).2.1
    have l := hx.2.2
    have r := hz.2.2
    have p := hz.2.1
    unfold near lag at p
    rw [e,Nat.mul_one]
    split at p <;> omega

private theorem dilate (a : Nat → Nat) (M N V W D : Nat)
    (dp : 0 < D) (ww : W = 2*D*(V+1))
    (few : 2*V ≤ M) (mp : 0 < M) (n : 2*D*(M*(16*W)) ≤ N)
    (size : 4*W * total a N ≤ M*N) :
    D * total (near a V) N ≤ N := by
  have wp : 0 < W := ww.symm ▸ Nat.mul_pos (by omega) (by omega)
  let B := 16*W
  have bp : 0 < B := by unfold B; omega
  have bn : B ≤ N := by
    have q : M*B ≤ 2*D*(M*B) := Nat.le_mul_of_pos_left _ (by omega)
    exact Nat.le_trans (Nat.le_mul_of_pos_left _ mp) (Nat.le_trans q n)
  have space : 8*W*(N/B+1) ≤ N := by
    have dv := Nat.div_mul_le_self N B
    rw [Nat.mul_comm] at dv
    rw [Nat.mul_add,Nat.mul_one]
    unfold B at *
    rw [Nat.mul_assoc] at dv
    rw [Nat.mul_assoc]
    all_goals omega
  obtain ⟨m,tips,sources⟩ := census a B M N V bp
  have ms : W*m ≤ N := by
    have cost := Nat.mul_le_mul_right m few
    rw [Nat.mul_assoc] at cost
    have h : M*m ≤ 2*total a N + 4*(M*(N/B+1)) := by
      rw [Nat.mul_left_comm M 2] at sources
      omega
    have e := Nat.mul_le_mul_left (2*W) h
    have x := Nat.mul_le_mul_left M space
    rw [Nat.mul_add,← Nat.mul_assoc (2*W) 2,show 2*W*2=4*W by omega, ← Nat.mul_assoc (2*W) 4,
      show 2*W*4=8*W by omega,Nat.mul_left_comm (8*W) M, Nat.mul_left_comm (2*W) M,
      Nat.mul_assoc 2 W, Nat.mul_left_comm M 2] at e
    apply Nat.le_of_mul_le_mul_left _ mp
    omega
  have u := Nat.mul_le_mul_left (2*D) tips
  rw [Nat.mul_add, ← Nat.mul_assoc (2*D) (V+1),← ww, Nat.mul_assoc 2] at u
  unfold B at u
  omega

/-- A finite unconditional estimate on the actual prime roots. -/
theorem prime_bound (N b V D : Nat) (dp : 0 < D)
    (dyad : N ≤ 2^b)
    (big : 2*D*(4*(2*D*(V+1))*(4*b+8)*(16*(2*D*(V+1)))) ≤ N) :
    D * total (near (d nthPrime 1) V) N ≤ N := by
  let W := 2*D*(V+1)
  let M := 4*W*(4*b+8)
  have v : V+1 ≤ W := Nat.le_mul_of_pos_left _ (by omega)
  have l : 4*W ≤ M := Nat.le_mul_of_pos_right _ (by omega)
  have mp : 0 < M := by omega
  have pos := Nat.mul_pos (by omega : 0 < 2*D) (Nat.mul_pos mp (by omega : 0 < 16*W))
  have np := Nat.lt_of_lt_of_le pos big
  apply dilate _ M _ _ W _ dp rfl (by omega) mp big
  have h := PrimeSpacingMass.dyadic N b np dyad
  rw [← gapmass] at h
  unfold M
  rw [Nat.mul_assoc (4*W) (4*b+8)]
  apply Nat.mul_le_mul_left; omega


def factor (D : Nat) := 2*D*(4*(2*D)*4*(16*(2*D)))

theorem finite (N b V D : Nat) (dp : 0 < D) (dyad : N ≤ 2^b)
    (big : factor D*(b+2)*(V+1)^2 ≤ N) :
    D * total (near (d nthPrime 1) V) N ≤ N := by
  apply prime_bound N b V D dp dyad
  rw [show 4*b+8=4*(b+2) by omega]
  unfold factor at big
  rw [Nat.pow_two] at big
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) big

/- The lag is at most about the square root of the index divided
by its binary logarithm. -/
open Classical in
noncomputable def shortLag (s : Nat) := if ∃ b : Nat, s < 2^b ∧
    (lag (d nthPrime 1) s + 1)^2 * (b+2)^2 ≤ s then 1 else 0

private theorem enlarge {x b : Nat} (p : 0 < b) (fit : x * (b+2)^2 ≤ 2^b)
    (j : Nat) (up : b ≤ j) : x * (j+2)^2 ≤ 2^j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases eq : b=j+1
    · rwa [← eq]
    have e : (j+1+2)^2 ≤ (j+2)^2*2 := by
      have r : j+1+2=j+2+1 := by omega
      rw [r,Nat.pow_two,Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
      have : 3*(j+2) ≤ (j+2)*(j+2) := Nat.mul_le_mul_right _ (by omega)
      omega
    apply Nat.le_trans (Nat.mul_le_mul_left x e)
    rw [← Nat.mul_assoc,Nat.pow_succ]
    exact Nat.mul_le_mul_right 2 (ih (by omega))

private theorem fits {s j : Nat} (limit : s < 2^j) (h : 0 < shortLag s) :
    (lag (d nthPrime 1) s + 1)^2 * (j+2)^2 ≤ 2^j := by
  unfold shortLag at h
  split at h
  · next v =>
      obtain ⟨b,big,ok⟩ := v
      have pos : 0 < b := by
        by_cases z : b=0
        · subst b
          have u := Nat.pow_pos (by omega : 0 < lag (d nthPrime 1) s + 1) (n:=2)
          simp only [Nat.pow_zero,Nat.zero_add] at *
          omega
        omega
      by_cases le : b ≤ j
      · exact enlarge pos (Nat.le_trans ok (by omega)) j le
      exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : j+2 ≤ b+2) 2))
        (Nat.le_trans ok (by omega))
  omega

private theorem cutoff (b n : Nat) (h : n ≤ 2^b) :
    (∀ s, s < n → shortLag s = 0) ∨
    ∃ V, (V+1)^2*(b+2)^2 ≤ 2^b ∧ ∀ s, s < n → 0 < shortLag s → lag (d nthPrime 1) s ≤ V := by
  induction n with
  | zero => exact .inl (by intros; omega)
  | succ n ih =>
    by_cases pin : 0 < shortLag n
    · let W := lag (d nthPrime 1) n
      have ww := fits h pin
      rcases ih (by omega) with a|⟨V,l,u⟩
      · refine .inr ⟨W,ww,fun s ls ps => ?_⟩
        by_cases eq : s=n
        · rw [eq]; exact Nat.le_refl _
        have := a s (by omega); omega
      refine .inr ⟨max V W,?_,fun s ls ps => ?_⟩
      · by_cases vw : V ≤ W
        · rwa [Nat.max_eq_right vw]
        rwa [Nat.max_eq_left (by omega : W ≤ V)]
      by_cases eq : s=n
      · rw [eq]; exact Nat.le_max_right _ _
      exact Nat.le_trans (u s (by omega) ps) (Nat.le_max_left _ _)
    rcases ih (by omega) with a|⟨V,l,u⟩
    · exact .inl (by intro s ls; by_cases eq : s=n; rw [eq]; omega; exact a s (by omega))
    exact .inr ⟨V,l,fun s ls ps => u s (by by_cases eq : s=n; subst s; omega; omega) ps⟩


/-- Unconditional natural density zero for prime rows with short lag.
This is a conclusion on row indices and uses no outside estimates. -/
theorem prime_shortLag : BoundaryDensity.ZeroMean shortLag := by
  intro D
  by_cases z : D=0
  · exact ⟨0,fun n _ => by simp [z]⟩
  refine ⟨2^(2*factor D)+1,fun N large => ?_⟩
  obtain ⟨b,dyad,least⟩ := least_nat_witness (P:=fun j => N ≤ 2^j)
    ⟨N,Nat.le_of_lt Nat.lt_two_pow_self⟩
  have jbig : 2*factor D < b := by
    apply Nat.lt_of_not_ge
    intro le
    have := Nat.pow_le_pow_right (by decide : 0 < 2) le
    omega
  have ub : 2^b ≤ 2*N := by
    cases b with
    | zero => omega
    | succ l =>
      have h : ¬ N ≤ 2^l := fun u => Nat.not_succ_le_self l (least l u)
      rw [Nat.pow_succ]; omega
  change D * total shortLag N ≤ _
  rcases cutoff b N dyad with all|⟨V,size,lim⟩
  · have zz : total shortLag N ≤ total (fun _ => 0) N :=
      mono _ _ _ (fun i hi => Nat.le_of_eq (all _ hi))
    have h (n : Nat) : total (fun _ => 0) n = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => exact ih
    rw [h] at zz
    rw [show total shortLag N=0 by omega,Nat.mul_zero]
    omega
  have test : total shortLag N ≤ total (near (d nthPrime 1) V) N := by
    apply mono
    intro s ls
    by_cases hit : 0 < shortLag s
    · have lo := lim s ls hit
      have pos : 0 < d (d nthPrime 1) s 0 := by
        rw [← d_restart,Nat.add_comm]
        have := prime_left_odd (k := s+1) (by omega)
        omega
      unfold near
      rw [ite_eq_left ⟨pos,lo⟩]
      unfold shortLag
      split <;> omega
    omega
  apply Nat.le_trans (Nat.mul_le_mul_left _ test)
  apply finite N b V D (by omega) dyad
  have h := Nat.mul_le_mul_right (b+2) (show 2*factor D ≤ b+2 by omega)
  have u := Nat.mul_le_mul_right ((V+1)^2) h
  rw [← Nat.pow_two,Nat.mul_comm ((b+2)^2),Nat.mul_assoc 2,Nat.mul_assoc 2] at u
  omega

end Conjecture.LagDensity
