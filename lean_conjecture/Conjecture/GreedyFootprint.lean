import Conjecture.PrimeLandmarks

namespace Conjecture.GreedyFootprint

/-- Follow a larger parent, choosing the left parent in a tie. -/
def leaf (a : Nat → Nat) : Nat → Nat → Nat
  | 0, i => i
  | s+1, i => if d a s (i+1) ≤ d a s i then leaf a s i else leaf a s (i+1)

theorem leaf_bounds (a : Nat → Nat) (s i : Nat) :
    i ≤ leaf a s i ∧ leaf a s i ≤ i+s ∧ d a s i ≤ a (leaf a s i) := by
  induction s generalizing i with
  | zero => simp [leaf, d]
  | succ s ih =>
    have left := ih i
    have right := ih (i+1)
    rw [leaf, d]
    unfold absDiff
    split <;> omega

/-- Two paths in the same row keep their left-to-right order down to
the raw sequence, including when they merge at a tie. -/
theorem leaf_mono (a : Nat → Nat) (s i j : Nat) (order : i≤j) :
    leaf a s i≤leaf a s j := by
  induction s generalizing i j with
  | zero => exact order
  | succ s ih =>
    by_cases same : i=j
    · subst j; exact Nat.le_refl _
    · simp only [leaf]
      split <;> split <;> apply ih <;> omega

theorem leaf_restart (a : Nat → Nat) (r s i : Nat) :
    leaf a (r+s) i = leaf a r (leaf (d a r) s i) := by
  induction s generalizing i with
  | zero => rfl
  | succ s ih =>
    change leaf a ((r+s)+1) i = leaf a r (leaf (d a r) (s+1) i)
    change (if d a (r+s) (i+1) ≤ d a (r+s) i then _ else _) =
      leaf a r (if d (d a r) s (i+1) ≤ d (d a r) s i then _ else _)
    rw [d_restart a r s, d_restart a r s]
    split <;> apply ih

private theorem infer_left (q x y : Nat) (hy : q ∣ y) (hd : q ∣ absDiff x y) : q ∣ x := by
  by_cases h : y ≤ x
  · unfold absDiff at hd
    rw [Nat.sub_eq_zero_of_le h, Nat.add_zero] at hd
    exact (Nat.dvd_sub_iff_left h hy).mp hd
  · have bound : x ≤ y := by omega
    unfold absDiff at hd
    rw [Nat.sub_eq_zero_of_le bound, Nat.zero_add] at hd
    rw [← Nat.sub_sub_self bound]
    exact Nat.dvd_sub hy hd

private theorem extend_left (a : Nat → Nat) (q s i : Nat) (tip : q ∣ d a s i)
    (rest : ∀ j, i < j → j ≤ i+s → q ∣ a j) : q ∣ a i := by
  induction s with
  | zero => exact tip
  | succ s ih =>
    have right : q ∣ d a s (i+1) := by
      have all := (PrimeLandmarks.divisible_seed_iff a q s (i+1) 1
        (fun j hj => rest _ (by omega) (by omega))).mpr (fun j hj => rest _ (by omega) (by omega))
      exact all 0 (by decide)
    exact ih (infer_left q _ _ right tip) (fun j hj hk => rest j hj (by omega))

/-- With no amplitude loss on the greedy path, the tip divides the whole base. -/
theorem lossless_divides (a : Nat → Nat) (s i : Nat)
    (equal : a (leaf a s i) = d a s i) :
    ∀ j, i ≤ j → j ≤ i+s → d a s i ∣ a j := by
  induction s generalizing i with
  | zero =>
    intro j lo hi
    have : j=i := by omega
    simp [this,d]
  | succ s ih =>
    have left := (leaf_bounds a s i).2.2
    have right := (leaf_bounds a s (i+1)).2.2
    rw [leaf] at equal
    split at equal
    · rename_i le
      have val : d a (s+1) i = d a s i := by
        simp only [d,absDiff] at equal ⊢; omega
      have zero : d a s (i+1)=0 := by simp only [d,absDiff] at equal; omega
      rw [val] at equal ⊢
      have old := ih i equal
      intro j lo hi
      by_cases inside : j ≤ i+s
      · exact old j lo inside
      · have all := (PrimeLandmarks.divisible_seed_iff a (d a s i) s (i+1) 1
          (fun u hu => old _ (by omega) (by omega))).mp (by
            intro u hu
            have : u=0 := by omega
            simp [this,zero])
        have last := all s (by omega)
        simpa only [show i+1+s=j by omega] using last
    · rename_i lt
      have val : d a (s+1) i = d a s (i+1) := by
        simp only [d,absDiff] at equal ⊢; omega
      have zero : d a s i=0 := by simp only [d,absDiff] at equal; omega
      rw [val] at equal ⊢
      have old := ih (i+1) equal
      intro j lo hi
      by_cases atLeft : j=i
      · subst j
        apply extend_left a _ s i (zero ▸ Nat.dvd_zero _)
        intro u hu hv
        exact old u (by omega) (by omega)
      · exact old j (by omega) (by omega)

private theorem slabs (a : Nat → Nat) (L k r i : Nat) :
    (∃ depth start v, r ≤ depth ∧ depth+L ≤ r+L*k ∧ i ≤ start ∧
      start+depth+L ≤ i+(r+L*k) ∧ d a (r+L*k) i ≤ v ∧
      d a (depth+L) start = v ∧ (∃ u ≤ L, d a depth (start+u) = v) ∧
      ∀ j ≤ L, v ∣ d a depth (start+j)) ∨
    d a (r+L*k) i + k ≤ a (leaf a (r+L*k) i) := by
  induction k generalizing i with
  | zero => simpa using Or.inr (leaf_bounds a r i).2.2
  | succ k ih =>
    let R := r+L*k
    let j := leaf (d a R) L i
    have eqn : r+L*(k+1) = R+L := by simp [R,Nat.mul_succ,Nat.add_assoc]
    have hb := leaf_bounds (d a R) L i
    change i ≤ j ∧ j ≤ i+L ∧ d (d a R) L i ≤ d a R j at hb
    rw [eqn]
    by_cases flat : d a R j = d (d a R) L i
    · refine Or.inl ⟨R,i,_,by dsimp [R]; omega, Nat.le_refl _, Nat.le_refl _,
        by omega, Nat.le_refl _, rfl, ?_, ?_⟩
      · exact ⟨j-i, by omega, by rw [show i+(j-i)=j by omega, d_restart a R L, flat]⟩
      · rw [d_restart a R L i]
        intro u hu
        exact lossless_divides (d a R) L i flat (i+u) (by omega) (by omega)
    · rcases ih j with ⟨depth,start,v,hr,hd,hs,hend,hv,hit,seed,all⟩ | hleaf
      · refine Or.inl ⟨depth,start,v,hr,by dsimp [R]; omega,by omega,?_,?_,hit,seed,all⟩
        · dsimp [R]; omega
        · rw [d_restart]; change d a R j ≤ v at hv; omega
      · right
        rw [leaf_restart, d_restart]
        change d a R j+k ≤ a (leaf a R j) at hleaf
        change d (d a R) L i+(k+1) ≤ a (leaf a R j)
        omega

/-- A failed prime half-apex has a horizontal block with an attained
common divisor. Its width depends on the half-gap of its own larger-parent
path, even when some other gap in the original cone is much larger. -/
theorem prime_failure_footprint (S : Nat) (bad : 2 ≤ h S 0) :
    let L := S / (h1 (leaf h1 S 0) - h S 0 + 1)
    ∃ depth start v, depth+L ≤ S ∧ start+depth+L ≤ S ∧ h S 0 ≤ v ∧
      2 ≤ v ∧ h (depth+L) start = v ∧ (∃ u ≤ L, h depth (start+u) = v) ∧
      ∀ j ≤ L, v ∣ h depth (start+j) := by
  let budget := h1 (leaf h1 S 0) - h S 0 + 1
  let L := S/budget
  change ∃ depth start v, depth+L ≤ S ∧ start+depth+L ≤ S ∧ h S 0 ≤ v ∧
    2 ≤ v ∧ h (depth+L) start = v ∧ (∃ u ≤ L, h depth (start+u) = v) ∧
    ∀ j ≤ L, v ∣ h depth (start+j)
  by_cases empty : L=0
  · refine ⟨S,0,h S 0,by omega,by omega,Nat.le_refl _,bad,by simp [empty],
        ⟨0,by omega,rfl⟩,?_⟩
    intro j hj
    simp [show j=0 by omega]
  have prod : budget*L ≤ S := by
    simpa [L,Nat.mul_comm] using Nat.div_mul_le_self S budget
  have enough := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero empty)).mpr prod
  have fit : h1 (leaf h1 S 0) < h S 0 + S/L := by dsimp [budget] at enough; omega
  have eqn : S%L + L*(S/L) = S := Nat.mod_add_div _ _
  have result := slabs h1 L (S/L) (S%L) 0
  rw [eqn] at result
  change h1 (leaf h1 S 0) < d h1 S 0 + S/L at fit
  rcases result with ⟨depth,start,v,_,hd,_,hend,hv,hit,seed,all⟩ | small
  · exact ⟨depth,start,v,hd,by omega,hv, Nat.le_trans bad hv,hit,seed,all⟩
  · omega

/-- If a source can only supply small entries at a cut, it can only supply
small entries thereafter, even outside the finite cone used to check the cut. -/
theorem source_after_cut (a : Nat → Nat) (R J B : Nat)
    (cut : ∀ j, j < J → d a R j ≤ B) (s i : Nat) (past : R ≤ s)
    (large : B < d a s i) : J ≤ leaf a s i := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le past
  let j := leaf (d a R) t i
  have value := (leaf_bounds (d a R) t i).2.2
  rw [d_restart] at large
  change d (d a R) t i ≤ d a R j at value
  have beyond : J ≤ j := by
    apply Nat.le_of_not_gt
    intro inside
    have := cut j inside
    omega
  rw [leaf_restart]
  exact Nat.le_trans beyond (leaf_bounds a R j).1

/-- At a cut, a cap on the descendants of small sources becomes a strict
upper bound at the root when the first cut entry excludes that divisor. -/
theorem strict_source_cap (a : Nat → Nat) (R G B t : Nat)
    (cap : ∀ i, a (leaf a R i) ≤ G → d a R i ≤ B)
    (marker : ¬ B ∣ d a R 0) (small : a (leaf a (R+t) 0) ≤ G) :
    d a (R+t) 0 < B := by
  let j := leaf (d a R) t 0
  rw [leaf_restart] at small
  have top := cap j small
  have upper := (leaf_bounds (d a R) t 0).2.2
  change d (d a R) t 0 ≤ d a R j at upper
  rw [d_restart]
  apply Nat.lt_of_not_ge
  intro large
  have eqn : d a R j = d (d a R) t 0 := by omega
  have dv := lossless_divides (d a R) t 0 eqn 0 (Nat.le_refl _) (by omega)
  rw [show d (d a R) t 0 = B by omega] at dv
  exact marker dv

/-- An apex saturating a source-specific cap at a cut inherits a parent that
attains the cap, and every cut entry in the cone is divisible by it. -/
theorem saturated_cut (a : Nat → Nat) (R s i G M : Nat)
    (cap : ∀ j, i ≤ j → j ≤ i+s → a (leaf a R j) ≤ G → d a R j ≤ M)
    (small : a (leaf a (R+s) i) ≤ G) (large : M ≤ d a (R+s) i) :
    (∃ j, i ≤ j ∧ j ≤ i+s ∧ a (leaf a R j) ≤ G ∧ d a R j = M) ∧
    ∀ k ≤ s, M ∣ d a R (i+k) := by
  let j := leaf (d a R) s i
  have range := leaf_bounds (d a R) s i
  change i ≤ j ∧ j ≤ i+s ∧ d (d a R) s i ≤ d a R j at range
  rw [leaf_restart] at small
  rw [d_restart] at large
  have limit := cap j range.1 range.2.1 small
  have tip : d (d a R) s i = M := by omega
  have eqn : d a R j = M := by omega
  refine ⟨⟨j,range.1,range.2.1,small,eqn⟩,?_⟩
  intro k hk
  rw [←tip]
  exact lossless_divides (d a R) s i (eqn.trans tip.symm) (i+k) (by omega) (by omega)

/-- Positive inputs already spend one unit in the first step. If this is the
only loss, a unit input occurs and every first difference in the cone is
divisible by the surviving amplitude. -/
theorem unit_loss_forces_grid (a : Nat → Nat) (s i G : Nat) (pos : ∀ j, 0 < a j)
    (size : 2 ≤ G) (small : a (leaf a (1+s) i) ≤ G)
    (large : G-1 ≤ d a (1+s) i) :
    (∃ k ≤ s+1, a (i+k) = 1) ∧ (∀ k ≤ s, G-1 ∣ d a 1 (i+k)) := by
  have cap (j : Nat) (_ : i ≤ j) (_ : j ≤ i+s) (src : a (leaf a 1 j) ≤ G) :
      d a 1 j ≤ G-1 := by
    have left := pos j
    have right := pos (j+1)
    change a (if a (j+1) ≤ a j then j else j+1) ≤ G at src
    change absDiff (a j) (a (j+1)) ≤ G-1
    unfold absDiff
    split at src <;> omega
  obtain ⟨⟨j,lo,hi,src,hit⟩,grid⟩ := saturated_cut a 1 s i G (G-1) cap small large
  refine ⟨?_,grid⟩
  have left := pos j
  have right := pos (j+1)
  change a (if a (j+1) ≤ a j then j else j+1) ≤ G at src
  change absDiff (a j) (a (j+1)) = G-1 at hit
  have one : a j=1 ∨ a (j+1)=1 := by
    unfold absDiff at hit
    split at src <;> omega
  rcases one with one|one
  · exact ⟨j-i,by omega,by rwa [show i+(j-i)=j by omega]⟩
  · exact ⟨j+1-i,by omega,by rwa [show i+(j+1-i)=j+1 by omega]⟩

/-- A cap of three at a cut with first entry one leaves exactly one unit
to spend above that cut if the root is to fail. The two stretches give
separate divisible blocks, one at the fixed cut and one at column zero. -/
private theorem single_loss_data (a : Nat → Nat) (R G t : Nat)
    (cap : ∀ i, a (leaf a R i) ≤ G → d a R i ≤ 3)
    (marker : d a R 0 = 1) (small : a (leaf a (R+t) 0) ≤ G)
    (bad : 2 ≤ d a (R+t) 0) :
    ∃ r j, r < t ∧ j+r ≤ t ∧ d a (R+r) j = 3 ∧
      (∀ k ≤ r, 3 ∣ d a R (j+k)) ∧ (∀ k ≤ t-(r+1), 2 ∣ d a (R+(r+1)) k) := by
  let b := d a R
  have low := strict_source_cap a R G 3 t cap (by rw [marker]; decide) small
  have tip : d b t 0 = 2 := by
    rw [d_restart] at bad low
    change d b t 0 < 3 at low
    change 2 ≤ d b t 0 at bad
    omega
  rw [leaf_restart] at small
  have upper : b (leaf b t 0) ≤ 3 := cap _ small
  have source : b (leaf b t 0) = 3 := by
    have base := (leaf_bounds b t 0).2.2
    by_cases eqn : b (leaf b t 0) = d b t 0
    · have dv := lossless_divides b t 0 eqn 0 (by omega) (by omega)
      rw [tip, show b 0 = 1 from marker] at dv
      omega
    · omega
  let atCut := fun (k : Nat) => leaf (d b k) (t-k) 0
  let val := fun k => d b k (atCut k)
  have atZero : val 0 = 3 := by simpa [val,atCut,d,Nat.sub_zero] using source
  have atEnd : val t = 2 := by simpa [val,atCut,leaf] using tip
  have compare (k : Nat) (hk : k ≤ t) :
      2 ≤ val k ∧ val k ≤ 3 ∧ b (leaf b k (atCut k)) = 3 := by
    have sum : k + (t-k) = t := by omega
    have comp := leaf_restart b k (t-k) 0
    rw [sum] at comp
    have same : b (leaf b k (atCut k)) = 3 := by
      change b (leaf b k (leaf (d b k) (t-k) 0)) = 3
      rw [← comp,source]
    have below := (leaf_bounds (d b k) (t-k) 0).2.2
    rw [← d_restart, sum, tip] at below
    have above := (leaf_bounds b k (atCut k)).2.2
    rw [same] at above
    exact ⟨below,above,same⟩
  obtain ⟨k,⟨hk,hit⟩,first⟩ := least_nat_witness
    (P := fun k => k ≤ t ∧ val k = 2) ⟨t,Nat.le_refl _,atEnd⟩
  cases k with
  | zero => omega
  | succ r =>
    have hr : r ≤ t := by omega
    have before := compare r hr
    have notTwo : val r ≠ 2 := fun same => (by have := first r ⟨hr,same⟩; omega)
    have earlier : val r = 3 := by omega
    have bottom := lossless_divides b r (atCut r) (before.2.2.trans earlier.symm)
    have fit := (leaf_bounds (d b r) (t-r) 0).2.1
    change atCut r ≤ 0 + (t-r) at fit
    have root : d (d b (r+1)) (t-(r+1)) 0 = 2 := by
      rw [← d_restart,show r+1+(t-(r+1))=t by omega,tip]
    have top := lossless_divides (d b (r+1)) (t-(r+1)) 0 (hit.trans root.symm)
    refine ⟨r,atCut r,by omega,by omega,?_,?_,?_⟩
    · rw [d_restart]; exact earlier
    · intro u hu
      have dv := bottom (atCut r+u) (by omega) (by omega)
      change val r ∣ b (atCut r+u) at dv
      simpa only [earlier] using dv
    · intro u hu
      have dv := top u (by omega) (by omega)
      rw [root] at dv
      rw [d_restart]
      exact dv

theorem split_at_single_loss (a : Nat → Nat) (R G t : Nat)
    (cap : ∀ i, a (leaf a R i) ≤ G → d a R i ≤ 3)
    (marker : d a R 0 = 1) (small : a (leaf a (R+t) 0) ≤ G)
    (bad : 2 ≤ d a (R+t) 0) :
    ∃ r j, r < t ∧ j+r ≤ t ∧
      (∀ k ≤ r, 3 ∣ d a R (j+k)) ∧ (∀ k ≤ t-(r+1), 2 ∣ d a (R+(r+1)) k) := by
  obtain ⟨r,j,hr,hj,_,bot,top⟩ := single_loss_data a R G t cap marker small bad
  exact ⟨r,j,hr,hj,bot,top⟩

private theorem zeros_to_right (a : Nat → Nat) (T c : Nat)
    (zero : ∀ k ≤ c, d a (T+k) 0 = 0) : d a T c = 0 := by
  have all (i k : Nat) (fit : i+k ≤ c) : d a (T+k) i = 0 := by
    induction i generalizing k with
    | zero => exact zero k (by omega)
    | succ i ih =>
      have next := ih (k+1) (by omega)
      rw [← Nat.add_assoc] at next
      simp only [d, ih k (by omega), absDiff, Nat.zero_sub, Nat.sub_zero,
        Nat.zero_add] at next
      exact next
  simpa using all c 0 (by omega)

/-- With at most three units left at a cut marked by one, the first failed
root must end a strictly longer run of zero parity bits than every completed
run since that cut. The bit at the failed root belongs to the terminal run. -/
theorem first_failure_zero_record (a : Nat → Nat) (R G t : Nat)
    (cap : ∀ i, a (leaf a R i) ≤ G → d a R i ≤ 3)
    (marker : d a R 0 = 1) (small : a (leaf a (R+t) 0) ≤ G)
    (safe : ∀ k < t, d a (R+k) 0 ≤ 1) (bad : 2 ≤ d a (R+t) 0) :
    ∃ r < t, d a (R+t) 0 = 2 ∧ d a (R+r) 0 = 1 ∧
      (∀ k ≤ r, 3 ∣ d a R (t-r+k)) ∧
      (∀ k, r < k → k ≤ t → d a (R+k) 0 % 2 = 0) ∧
      ∀ u, u+(t-r) ≤ r+1 → ∃ k < t-r, d a (R+(u+k)) 0 = 1 := by
  obtain ⟨r,j,hr,hj,hit,bot,top⟩ := single_loss_data a R G t cap marker small bad
  let c := t-r
  have cpos : 0 < c := by dsimp [c]; omega
  have cut_cap := strict_source_cap a R G 3 t cap (by rw [marker]; decide) small
  have tip : d a (R+t) 0 = 2 := by omega
  have upper (v i : Nat) (fit : v+i < c) : 2 ∣ d a (R+(r+1)+v) i := by
    induction v generalizing i with
    | zero => exact top i (by dsimp [c] at fit; omega)
    | succ v ih =>
      have l := ih i (by omega)
      have h := ih (i+1) (by omega)
      exact Nat.dvd_add (Nat.dvd_sub l h) (Nat.dvd_sub h l)
  have zeros (k : Nat) (lo : r < k) (hi : k < t) : d a (R+k) 0 = 0 := by
    have hv := upper (k-(r+1)) 0 (by dsimp [c]; omega)
    rw [show R+(r+1)+(k-(r+1)) = R+k by omega] at hv
    have bound := safe k hi
    omega
  have flat (i : Nat) (hi : i < c-1) : d a (R+(r+1)) i = 0 := by
    apply zeros_to_right
    intro k hk
    rw [Nat.add_assoc]
    exact zeros _ (by omega) (by dsimp [c] at hi; omega)
  have same (i : Nat) (hi : i < c) : d a (R+r) i = d a (R+r) 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have step := flat i (by omega)
      change absDiff (d a (R+r) i) (d a (R+r) (i+1)) = 0 at step
      have prev := ih (by omega)
      unfold absDiff at step
      omega
  have bound := safe r hr
  have jc : j = c := by
    apply Classical.byContradiction
    intro no
    have earlier := same j (by dsimp [c] at *; omega)
    omega
  subst j
  have link : 2 ∣ absDiff (d a (R+r) (c-1)) (d a (R+r) c) := by
    have edge := top (c-1) (by dsimp [c]; omega)
    change 2 ∣ absDiff (d a (R+r) (c-1)) (d a (R+r) (c-1+1)) at edge
    simpa only [show c-1+1=c by omega] using edge
  have last := same (c-1) (by omega)
  unfold absDiff at link
  have one : d a (R+r) 0 = 1 := by omega
  have wall (v i : Nat) (fit : v+i ≤ r) : 3 ∣ d a (R+v) (c+i) := by
    induction v generalizing i with
    | zero => exact bot i (by omega)
    | succ v ih =>
      have l := ih i (by omega)
      have h := ih (i+1) (by omega)
      exact Nat.dvd_add (Nat.dvd_sub l h) (Nat.dvd_sub h l)
  refine ⟨r,hr,tip,one,bot,?_,?_⟩
  · intro k lo hi
    by_cases e : k=t
    · simp [e,tip]
    · simp [zeros k lo (by omega)]
  · intro u hu
    apply Classical.byContradiction
    intro no
    have seed : d a (R+u) (c-1) = 0 := by
      apply zeros_to_right
      intro k hk
      have b := safe (u+k) (by change u+c ≤ r+1 at hu; omega)
      have ne : d a (R+(u+k)) 0 ≠ 1 := fun h => no ⟨k,by change k<c; omega,h⟩
      rw [Nat.add_assoc]; omega
    have carry (v : Nat) (fit : u+v ≤ r) : 3 ∣ d a (R+(u+v)) (c-1) := by
      induction v with
      | zero => rw [Nat.add_zero,seed]; decide
      | succ v ih =>
        have l := ih (by omega)
        have h := wall (u+v) 0 (by omega)
        simp only [Nat.add_zero] at h
        rw [show c=c-1+1 by omega] at h
        exact Nat.dvd_add (Nat.dvd_sub l h) (Nat.dvd_sub h l)
    have dv := carry (r-u) (by omega)
    rw [show u+(r-u)=r by change u+c ≤ r+1 at hu; omega, last,one] at dv
    omega

/-- A finite search for a four-divisible block at the initial cut is enough
to use the record test at a later cut. Bounds are local to the current cone. -/
theorem record_after_four_cut (a : Nat → Nat) (R G u t : Nat)
    (cap : ∀ i, a (leaf a R i) ≤ G → d a R i ≤ 4)
    (breaks : ∀ j ≤ t, ∃ k ≤ u, ¬ 4 ∣ d a R (j+k))
    (marker : d a (R+u) 0 = 1) (small : a (leaf a ((R+u)+t) 0) ≤ G)
    (safe : ∀ k < t, d a ((R+u)+k) 0 ≤ 1) (bad : 2 ≤ d a ((R+u)+t) 0) :
    ∃ r < t, d a ((R+u)+t) 0 = 2 ∧ d a ((R+u)+r) 0 = 1 ∧
      (∀ k ≤ r, 3 ∣ d a (R+u) (t-r+k)) ∧
      (∀ k, r < k → k ≤ t → d a ((R+u)+k) 0 % 2 = 0) ∧
      ∀ v, v+(t-r) ≤ r+1 → ∃ k < t-r, d a ((R+u)+(v+k)) 0 = 1 := by
  let b := d a (R+u)
  let j := leaf b t 0
  rw [leaf_restart a (R+u) t 0, leaf_restart a R u] at small
  have bound := cap _ small
  change d a R (leaf (d a R) u j) ≤ 4 at bound
  have val := (leaf_bounds (d a R) u j).2.2
  have size : b j ≤ 3 := by
    rw [show b j = d (d a R) u j from d_restart a R u j]
    apply Nat.le_of_not_gt
    intro large
    have eqn : d (d a R) u j = 4 := by omega
    have div := lossless_divides (d a R) u j (by omega)
    obtain ⟨k,hk,ne⟩ := breaks j (by simpa [j] using (leaf_bounds b t 0).2.1)
    exact ne (eqn ▸ div (j+k) (by omega) (by omega))
  have go := first_failure_zero_record b 0 3 t (fun _ h => h) marker (by simpa [j] using size)
    (fun k hk => by simpa only [Nat.zero_add,b,←d_restart] using safe k hk)
    (by simpa only [Nat.zero_add,b,←d_restart] using bad)
  simpa only [Nat.zero_add,Nat.add_zero,b,←d_restart] using go

end Conjecture.GreedyFootprint
