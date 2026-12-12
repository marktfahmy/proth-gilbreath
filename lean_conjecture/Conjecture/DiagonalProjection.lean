import Conjecture.Edge
import Conjecture.FiniteCheck

namespace Conjecture.DiagonalProjection

/-- Bit at depth `r` on the diagonal anchored at raw index `n` (for `r ≤ n`). -/
def diagBit (a : Nat → Nat) (n r : Nat) : Nat := bitRow a r (n-r)

/-- A dyadic move of the endpoint projects an odd entry forward, possibly
by increasing its depth by one stride. -/
theorem diagonal_step (a : Nat → Nat) (w b r : Nat) (hr : r ≤ b)
    (ho : diagBit a b r = 1) :
    diagBit a (b+2^w) r = 1 ∨ diagBit a (b+2^w) (r+2^w) = 1 := by
  unfold diagBit at *
  simp only [bitRow_exact] at *
  have hj := frobenius_jump a w r (b-r)
  have hp : 0 < 2^w := Nat.two_pow_pos w
  have he : b+2^w-r = b-r+2^w := by omega
  rw [show b+2^w-(r+2^w) = b-r by omega, he]
  omega

/-- Forward projection to any later endpoint of the same dyadic phase. -/
theorem diagonal_project_add (a : Nat → Nat) (w b r k : Nat) (hr : r ≤ b)
    (ho : diagBit a b r = 1) :
    ∃ s, r ≤ s ∧ s ≤ b+2^w*k ∧ s % 2^w = r % 2^w ∧
      diagBit a (b+2^w*k) s = 1 := by
  induction k with
  | zero => exact ⟨r, Nat.le_refl r, by simpa using hr, rfl, by simpa using ho⟩
  | succ k ih =>
    obtain ⟨s, hrs, hs, hmod, hodd⟩ := ih
    rw [Nat.mul_succ, ← Nat.add_assoc]
    rcases diagonal_step a w (b+2^w*k) s hs hodd with h | h
    · exact ⟨s, hrs, by omega, hmod, h⟩
    · exact ⟨s+2^w, by omega, by omega, by simpa using hmod, h⟩

theorem diagonal_project (a : Nat → Nat) (w b n r : Nat)
    (hr : r ≤ b) (hbn : b ≤ n) (hphase : b % 2^w = n % 2^w)
    (ho : diagBit a b r = 1) :
    ∃ s, r ≤ s ∧ s ≤ n ∧ s % 2^w = r % 2^w ∧ diagBit a n s = 1 := by
  have hk : b / 2^w ≤ n / 2^w := Nat.div_le_div_right hbn
  have he : n = b+2^w*(n/2^w-b/2^w) := calc
    n = n % 2^w + 2^w*(n/2^w) := (Nat.mod_add_div n (2^w)).symm
    _ = b % 2^w + 2^w*(b/2^w+(n/2^w-b/2^w)) := by
      rw [Nat.add_sub_of_le hk, hphase]
    _ = b+2^w*(n/2^w-b/2^w) := by
      rw [Nat.mul_add, ← Nat.add_assoc, Nat.mod_add_div]
  have H := diagonal_project_add a w b r (n/2^w-b/2^w) hr ho
  rwa [← he] at H

/-- Odd depths on a finite anchored diagonal, enumerated without repetition. -/
def oddDepths (a : Nat → Nat) (n : Nat) : List Nat :=
  (List.range (n+1)).filter (fun r => diagBit a n r == 1)

private theorem length_oddDepths_aux (a : Nat → Nat) (n t : Nat) (ht : t ≤ n+1) :
    ((List.range t).filter (fun r => diagBit a n r == 1)).length =
      edgeOnes a t (n+1-t) := by
  induction t with
  | zero => simp [edgeOnes]
  | succ t ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih (by omega)]
    rw [show n+1-(t+1) = n-t by omega, edgeOnes,
      show n-t+1 = n+1-t by omega]
    have H : diagBit a n t ≤ 1 := by
      unfold diagBit
      rw [bitRow_exact]
      omega
    change edgeOnes a t (n+1-t) + (([t] : List Nat).filter (fun r => diagBit a n r == 1)).length =
      edgeOnes a t (n+1-t) + diagBit a n t
    by_cases h : diagBit a n t = 1
    · simp [h]
    · have hz : diagBit a n t = 0 := by omega
      simp [hz]

theorem length_oddDepths (a : Nat → Nat) (n : Nat) :
    (oddDepths a n).length = edgeOnes a (n+1) 0 := by
  unfold oddDepths
  simpa using length_oddDepths_aux a n (n+1) (by omega)

theorem diagBit_restart (a : Nat → Nat) (n r cut : Nat)
    (hcut : cut ≤ r) (hr : r ≤ n) :
    diagBit (d a cut) (n-cut) (r-cut) = diagBit a n r := by
  unfold diagBit
  rw [bitRow_exact, bitRow_exact, ← d_restart]
  rw [show cut+(r-cut) = r by omega, show n-cut-(r-cut) = n-r by omega]

/-- A list of distinct witnessed depth residues gives a lower bound on the
number of odd entries in every subsequent diagonal of the endpoint phase.
Witnesses may be taken from different earlier diagonals. -/
theorem projected_class_count (a : Nat → Nat) (w n : Nat) (cs : List Nat)
    (hd : cs.Nodup)
    (hw : ∀ c ∈ cs, ∃ b r, r ≤ b ∧ b ≤ n ∧ b % 2^w = n % 2^w ∧
      r % 2^w = c ∧ diagBit a b r = 1) :
    cs.length ≤ edgeOnes a (n+1) 0 := by
  let rs := (oddDepths a n).map (fun s => s % 2^w)
  have hsub : cs ⊆ rs := by
    intro c hc
    obtain ⟨b,r,hr,hbn,hphase,hclass,hodd⟩ := hw c hc
    obtain ⟨s,_,hs,hsclass,hsodd⟩ := diagonal_project a w b n r hr hbn hphase hodd
    apply List.mem_map.mpr
    refine ⟨s, ?_, hsclass.trans hclass⟩
    simp [oddDepths, hsodd]
    omega
  have H := hd.length_le_of_subset hsub
  simpa [rs, length_oddDepths] using H

/-- The same lower bound can be restricted to a diagonal tail beginning
at a fixed cut, provided every original witness is at or below that cut
in depth. Classes here are measured in the original depth coordinates. -/
theorem projected_class_count_from (a : Nat → Nat) (w n cut : Nat) (cs : List Nat)
    (hcut : cut ≤ n) (hd : cs.Nodup)
    (hw : ∀ c ∈ cs, ∃ b r, cut ≤ r ∧ r ≤ b ∧ b ≤ n ∧ b % 2^w = n % 2^w ∧
      r % 2^w = c ∧ diagBit a b r = 1) :
    cs.length ≤ edgeOnes (d a cut) (n-cut+1) 0 := by
  let rs := (oddDepths (d a cut) (n-cut)).map (fun s => (s+cut) % 2^w)
  have hsub : cs ⊆ rs := by
    intro c hc
    obtain ⟨b,r,hcr,hr,hbn,hphase,hclass,hodd⟩ := hw c hc
    obtain ⟨s,hrs,hs,hsclass,hsodd⟩ := diagonal_project a w b n r hr hbn hphase hodd
    have hsc : cut ≤ s := Nat.le_trans hcr hrs
    apply List.mem_map.mpr
    refine ⟨s-cut, ?_, ?_⟩
    · have he := diagBit_restart a n s cut hsc hs
      simp [oddDepths, he, hsodd]
      omega
    · rw [Nat.sub_add_cancel hsc]
      exact hsclass.trans hclass
  have H := hd.length_le_of_subset hsub
  simpa [rs, length_oddDepths] using H

private def checkedRow (X r : Nat) : List Nat :=
  Nat.rec (primesBelow X) (fun _ xs => finiteDiff xs) r

private theorem checkedRow_eq (X r i : Nat) (inside : i < (checkedRow X r).length) :
    (checkedRow X r)[i]! = d nthPrime r i := by
  induction r generalizing i with
  | zero => exact primesBelow_get inside
  | succ r ih => exact finiteDiff_agrees ih i inside

private theorem checkedRow_length (X r : Nat) :
    (checkedRow X r).length = (primesBelow X).length - r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change (finiteDiff (checkedRow X r)).length = (primesBelow X).length-(r+1)
    rw [finiteDiff_length, ih]
    omega

private def checkedBit (X b r : Nat) : Nat :=
  ((checkedRow X (r+1))[b-r+1]! / 2) % 2

private theorem checkedBit_eq (X b r : Nat) (hr : r ≤ b)
    (hb : b+2 < (primesBelow X).length) : checkedBit X b r = diagBit h1 b r := by
  unfold checkedBit diagBit
  rw [checkedRow_eq X (r+1) (b-r+1) (by rw [checkedRow_length]; omega)]
  rw [prime_tail_half, bitRow_exact]
  change (2*h r (b-r)/2)%2 = h r (b-r)%2
  omega

private def witness4 (q l : Fin 4) : Nat :=
  ([[0,4,8,8], [1,5,17,9], [14,2,2,10], [3,3,19,3]] : List (List Nat))[q.val]![l.val]!

set_option maxRecDepth 8192 in
private theorem checkedWitnesses4 : ∀ q l : Fin 4,
    l.val ≤ witness4 q l ∧ witness4 q l ≤ 19 ∧
    witness4 q l % 4 = q.val ∧ checkedBit 256 (witness4 q l) l.val = 1 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem checkedLength256 : (primesBelow 256).length = 54 := by
  decide +kernel

/-- Every sufficiently long canonical half-gap diagonal has at least four
odd cells, certified using genuine primes below 256. -/
theorem prime_diagonal_four (n : Nat) (hn : 16 ≤ n) :
    4 ≤ edgeOnes h1 (n+1) 0 := by
  apply projected_class_count h1 2 n (List.range 4) (List.nodup_range)
  intro c hc
  have hlt := List.mem_range.mp hc
  let q : Fin 4 := ⟨n%4, Nat.mod_lt n (by decide)⟩
  let l : Fin 4 := ⟨c, hlt⟩
  obtain ⟨hr,hb,hphase,hodd⟩ := checkedWitnesses4 q l
  change witness4 q l % 4 = n % 4 at hphase
  refine ⟨witness4 q l, c, hr, by omega, hphase, ?_, ?_⟩
  · exact Nat.mod_eq_of_lt hlt
  · rw [checkedBit_eq 256 _ _ hr (by rw [checkedLength256]; omega)] at hodd
    exact hodd

private def witness8 (q l : Fin 8) : Nat :=
  ([[0,24,8,8,8,8,8,8],
    [1,17,17,9,17,9,17,9],
    [18,2,2,10,26,18,10,10],
    [3,3,19,3,67,27,19,11],
    [28,4,20,36,4,12,12,12],
    [5,5,45,21,21,5,21,13],
    [14,6,14,14,14,14,6,22],
    [7,7,23,15,23,15,31,7]] : List (List Nat))[q.val]![l.val]!

set_option maxRecDepth 8192 in
private theorem checkedWitnesses7 : ∀ q l : Fin 8, l.val ≠ 4 →
    l.val ≤ witness8 q l ∧ witness8 q l ≤ 45 ∧
    witness8 q l % 8 = q.val ∧ checkedBit 256 (witness8 q l) l.val = 1 := by
  decide +kernel

/-- Seven depth classes are filled on every late diagonal using only
the smaller prime prefix below 256. -/
theorem prime_diagonal_seven (n : Nat) (hn : 38 ≤ n) :
    7 ≤ edgeOnes h1 (n+1) 0 := by
  apply projected_class_count h1 3 n [0,1,2,3,5,6,7] (by decide)
  intro c hc
  have hcl : c < 8 ∧ c ≠ 4 := by simp at hc; omega
  let q : Fin 8 := ⟨n%8, Nat.mod_lt n (by decide)⟩
  let l : Fin 8 := ⟨c, hcl.1⟩
  obtain ⟨hr,hb,hphase,hodd⟩ := checkedWitnesses7 q l hcl.2
  change witness8 q l % 8 = n % 8 at hphase
  refine ⟨witness8 q l, c, hr, by omega, hphase, ?_, ?_⟩
  · exact Nat.mod_eq_of_lt hcl.1
  · rw [checkedBit_eq 256 _ _ hr (by rw [checkedLength256]; omega)] at hodd
    exact hodd

set_option maxRecDepth 8192 in
private theorem checkedWitnesses8 : ∀ q l : Fin 8,
    l.val ≤ witness8 q l ∧ witness8 q l ≤ 67 ∧
    witness8 q l % 8 = q.val ∧ checkedBit 350 (witness8 q l) l.val = 1 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem checkedLength350 : (primesBelow 350).length = 70 := by
  decide +kernel

/-- Eight pairwise distinct depth classes remain occupied on all sufficiently
late canonical half-gap diagonals, using only primes below 350. -/
theorem prime_diagonal_eight (n : Nat) (hn : 60 ≤ n) :
    8 ≤ edgeOnes h1 (n+1) 0 := by
  apply projected_class_count h1 3 n (List.range 8) (List.nodup_range)
  intro c hc
  have hlt := List.mem_range.mp hc
  let q : Fin 8 := ⟨n%8, Nat.mod_lt n (by decide)⟩
  let l : Fin 8 := ⟨c, hlt⟩
  obtain ⟨hr,hb,hphase,hodd⟩ := checkedWitnesses8 q l
  change witness8 q l % 8 = n % 8 at hphase
  refine ⟨witness8 q l, c, hr, by omega, hphase, ?_, ?_⟩
  · exact Nat.mod_eq_of_lt hlt
  · rw [checkedBit_eq 350 _ _ hr (by rw [checkedLength350]; omega)] at hodd
    exact hodd

end Conjecture.DiagonalProjection
