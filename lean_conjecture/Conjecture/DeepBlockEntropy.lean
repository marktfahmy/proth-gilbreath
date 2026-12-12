import Conjecture.BlockFibers
import Conjecture.FoldInterval
import Conjecture.Extremal

namespace Conjecture.DeepBlockEntropy

private theorem absDiff_comm (a b : Nat) : absDiff a b = absDiff b a := by
  unfold absDiff
  omega

/-- Every iterated endpoint fold is strictly 1-Lipschitz on consecutive natural inputs:
stepping the input by `1` changes the folded output by exactly `1`. -/
theorem endpointFold_succ_absDiff_eq_one (cs : List Nat) (x : Nat) :
    absDiff (endpointFold cs x) (endpointFold cs (x + 1)) = 1 := by
  induction cs generalizing x with
  | nil =>
    simp [endpointFold, absDiff]
  | cons c cs ih =>
    simp only [endpointFold]
    by_cases h : x + 1 ≤ c
    · have hrel : absDiff c x = absDiff c (x + 1) + 1 := by unfold absDiff; omega
      rw [hrel, absDiff_comm]
      exact ih (absDiff c (x + 1))
    · have hrel : absDiff c (x + 1) = absDiff c x + 1 := by unfold absDiff; omega
      rw [hrel]
      exact ih (absDiff c x)

/-- A predicate on outputs is anti-adjacent when no two accepted values are at distance `1`. -/
def AntiAdjacent (P : Nat → Prop) : Prop :=
  ∀ a b, P a → P b → absDiff a b ≠ 1

/-- Any two-valued set `{0, d}` with `d ≠ 1` is anti-adjacent. -/
theorem twoValued_antiAdjacent (d : Nat) (hd : d ≠ 1) :
    AntiAdjacent (fun y => y = 0 ∨ y = d) := by
  intro a b ha hb
  unfold absDiff
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega

/-- Universal 1-Lipschitz anti-adjacency bound: among `G` consecutive inputs `1, ..., G`,
at most `(G + 1) / 2` map into any anti-adjacent target set under any endpoint fold `cs`,
independent of the depth `cs.length`. -/
theorem antiAdjacent_filter_count (G : Nat) (P : Nat → Prop) [DecidablePred P]
    (hA : AntiAdjacent P) (cs : List Nat) :
    ((List.range G).filter (fun j => decide (P (endpointFold cs (j + 1))))).length ≤
      (G + 1) / 2 := by
  match G with
  | 0 => simp
  | 1 =>
    simp only [List.range_succ, List.range_zero, List.nil_append, List.filter_cons,
      List.filter_nil]
    split <;> simp
  | G + 2 =>
    have ih := antiAdjacent_filter_count G P hA cs
    have hpair : ¬ (P (endpointFold cs (G + 1)) ∧ P (endpointFold cs (G + 2))) := by
      rintro ⟨h1, h2⟩
      exact hA _ _ h1 h2 (endpointFold_succ_absDiff_eq_one cs (G + 1))
    rw [List.range_succ, List.range_succ, List.filter_append, List.filter_append,
      List.length_append, List.length_append]
    simp only [List.filter_cons, List.filter_nil]
    by_cases h1 : P (endpointFold cs (G + 1)) <;>
      by_cases h2 : P (endpointFold cs (G + 2)) <;>
      simp [h1, h2] at hpair ⊢ <;> omega

private theorem flatMap_length_le {α β : Type} (xs : List α) (f : α → List β) (k : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ k) : (xs.flatMap f).length ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

private theorem flatMap_length_eq {α β : Type} (xs : List α) (f : α → List β) (k : Nat)
    (h : ∀ x ∈ xs, (f x).length = k) : (xs.flatMap f).length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

/-- All length-`r` words over `{1, ..., G}`. -/
def boundedPrefixes (G : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | r + 1 =>
    (boundedPrefixes G r).flatMap (fun p =>
      ((List.range G).map (· + 1)).map (fun x => p ++ [x]))

theorem boundedPrefixes_length (G r : Nat) : (boundedPrefixes G r).length = G ^ r := by
  induction r with
  | zero => simp [boundedPrefixes]
  | succ r ih =>
    simp only [boundedPrefixes, Nat.pow_succ]
    rw [flatMap_length_eq _ _ G (by intro p _; simp), ih]

theorem boundedPrefixes_mem (G r : Nat) (a : Nat → Nat)
    (ha : ∀ i, i < r → 1 ≤ a i ∧ a i ≤ G) :
    BlockFibers.rawPrefix a r ∈ boundedPrefixes G r := by
  induction r with
  | zero => simp [BlockFibers.rawPrefix, boundedPrefixes]
  | succ r ih =>
    apply List.mem_flatMap.mpr
    refine ⟨BlockFibers.rawPrefix a r, ih (fun i hi => ha i (by omega)), ?_⟩
    apply List.mem_map.mpr
    refine ⟨a r, ?_, ?_⟩
    · apply List.mem_map.mpr
      have har := ha r (by omega)
      exact ⟨a r - 1, List.mem_range.mpr (by omega), by omega⟩
    · simp [BlockFibers.rawPrefix, List.range_succ]

/-- One-step bounded extensions of a prefix `p` whose row-`r` output at column `j` passes `P`. -/
def boundedNextWords (G r j : Nat) (P : Nat → List Nat → Nat → Bool) (p : List Nat) :
    List (List Nat) :=
  (((List.range G).map (· + 1)).filter
    (fun x => P j p (endpointFold (endpointNeighbors (fun k => p[k]!) r j) x))).map
    (fun x => p ++ [x])

/-- All `m`-step bounded extensions of `start` passing an adaptive predicate `P` at depth `r`. -/
def boundedExtensions (G r : Nat) (P : Nat → List Nat → Nat → Bool) (start : List Nat) :
    Nat → List (List Nat)
  | 0 => [start]
  | j + 1 => (boundedExtensions G r P start j).flatMap (boundedNextWords G r j P)

private theorem filter_map_length {α β : Type} (xs : List α) (f : α → β) (q : β → Bool) :
    ((xs.map f).filter q).length = (xs.filter (fun x => q (f x))).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.filter_cons]
    cases q (f x) <;> simp [ih]

theorem boundedExtensions_spec (G r m : Nat) (start : List Nat)
    (P : Nat → List Nat → Nat → Prop) [∀ j p, DecidablePred (P j p)]
    (hA : ∀ j p, j < m → AntiAdjacent (P j p)) :
    let Pb := fun j p y => decide (P j p y)
    (boundedExtensions G r Pb start m).length ≤ ((G + 1) / 2) ^ m ∧
    ∀ a, BlockFibers.rawPrefix a r = start →
      (∀ i, r ≤ i → i < r + m → 1 ≤ a i ∧ a i ≤ G) →
      (∀ j, j < m → P j (BlockFibers.rawPrefix a (r + j)) (d a r j)) →
      BlockFibers.rawPrefix a (r + m) ∈ boundedExtensions G r Pb start m := by
  dsimp only
  induction m with
  | zero =>
    exact ⟨by simp [boundedExtensions], fun a hhead _ _ => by simpa [boundedExtensions] using hhead⟩
  | succ m ih =>
    obtain ⟨hsize, hcov⟩ := ih (fun j p hj => hA j p (by omega))
    constructor
    · have hcap := flatMap_length_le
        (boundedExtensions G r (fun j p y => decide (P j p y)) start m)
        (boundedNextWords G r m (fun j p y => decide (P j p y)))
        ((G + 1) / 2) (by
          intro p _
          simp only [boundedNextWords, List.length_map, filter_map_length]
          exact antiAdjacent_filter_count G (P m p) (hA m p (by omega))
            (endpointNeighbors (fun k => p[k]!) r m))
      change ((boundedExtensions G r (fun j p y => decide (P j p y)) start m).flatMap _).length ≤ _
      rw [Nat.pow_succ]
      exact Nat.le_trans hcap (Nat.mul_le_mul_right _ hsize)
    · intro a hhead ha hacc
      let p := BlockFibers.rawPrefix a (r + m)
      have hfound := hcov a hhead (fun i hi1 hi2 => ha i hi1 (by omega))
        (fun j hj => hacc j (by omega))
      have hsame : ∀ k, k < r + m → p[k]! = a k := by
        intro k hk
        simp [p, BlockFibers.rawPrefix, hk]
      have heq := difference_eq_endpointFold (a := fun k => p[k]!) (b := a) r m
        (fun k _ hk => (hsame k (by omega)).symm)
      apply List.mem_flatMap.mpr
      refine ⟨p, hfound, List.mem_map.mpr ⟨a (r + m), ?_, ?_⟩⟩
      · apply List.mem_filter.mpr
        constructor
        · apply List.mem_map.mpr
          have har := ha (r + m) (by omega) (by omega)
          exact ⟨a (r + m) - 1, List.mem_range.mpr (by omega), by omega⟩
        · have hmatch : endpointFold (endpointNeighbors (fun k => p[k]!) r m) (a (r + m)) =
              d a r m := by
            rw [Nat.add_comm r m]
            exact heq.symm
          rw [hmatch]
          exact decide_eq_true (hacc m (by omega))
      · rw [show r + (m + 1) = (r + m) + 1 by omega]
        simp [p, BlockFibers.rawPrefix, List.range_succ]

/-- Exact deep anti-adjacent word count: at ANY depth `r ≥ 0`, every adaptive sequence of
anti-adjacent predicates on `m` consecutive row-`r` cells has a word cover of size at
most `G ^ r * ((G + 1) / 2) ^ m` (no `2 ^ r` factor!). -/
theorem deep_antiAdjacent_word_count (G r m : Nat)
    (P : Nat → List Nat → Nat → Prop) [∀ j p, DecidablePred (P j p)]
    (hA : ∀ j p, j < m → AntiAdjacent (P j p)) :
    ∃ words : List (List Nat),
      words.length ≤ G ^ r * ((G + 1) / 2) ^ m ∧
      ∀ a, (∀ i, i < r + m → 1 ≤ a i ∧ a i ≤ G) →
        (∀ j, j < m → P j (BlockFibers.rawPrefix a (r + j)) (d a r j)) →
        BlockFibers.rawPrefix a (r + m) ∈ words := by
  let Pb := fun j p y => decide (P j p y)
  let words := (boundedPrefixes G r).flatMap (fun start => boundedExtensions G r Pb start m)
  refine ⟨words, ?_, ?_⟩
  · have hbound := flatMap_length_le (boundedPrefixes G r)
      (fun start => boundedExtensions G r Pb start m) (((G + 1) / 2) ^ m)
      (fun start _ => (boundedExtensions_spec G r m start P hA).1)
    simpa only [words, boundedPrefixes_length] using hbound
  · intro a ha hacc
    apply List.mem_flatMap.mpr
    refine ⟨BlockFibers.rawPrefix a r, boundedPrefixes_mem G r a (fun i hi => ha i (by omega)), ?_⟩
    exact (boundedExtensions_spec G r m (BlockFibers.rawPrefix a r) P hA).2
      a rfl (fun i _ hi => ha i hi) hacc

/-- Deep `{0, dVal}`-block word count for any fixed `dVal ≠ 1` and any depth `r ≥ 0`. -/
theorem deep_twoValued_word_count (G r m dVal : Nat) (hd : dVal ≠ 1) :
    ∃ words : List (List Nat),
      words.length ≤ G ^ r * ((G + 1) / 2) ^ m ∧
      ∀ a, (∀ i, i < r + m → 1 ≤ a i ∧ a i ≤ G) →
        (∀ j, j < m → d a r j = 0 ∨ d a r j = dVal) →
        BlockFibers.rawPrefix a (r + m) ∈ words :=
  deep_antiAdjacent_word_count G r m (fun _ _ y => y = 0 ∨ y = dVal)
    (fun _ _ _ => twoValued_antiAdjacent dVal hd)

/-- Candidate values `{0, 2, 3, ..., G}` (length `G` whenever `1 ≤ G`). -/
def nonOneValues (G : Nat) : List Nat :=
  0 :: (List.range (G - 1)).map (· + 2)

private theorem nonOneValues_length (G : Nat) (hG : 1 ≤ G) :
    (nonOneValues G).length = G := by
  simp [nonOneValues]
  omega

private theorem mem_nonOneValues {G d : Nat} (hdG : d ≤ G) (hd1 : d ≠ 1) :
    d ∈ nonOneValues G := by
  unfold nonOneValues
  by_cases hd0 : d = 0
  · subst hd0; simp
  · apply List.mem_cons_of_mem
    apply List.mem_map.mpr
    exact ⟨d - 2, List.mem_range.mpr (by omega), by omega⟩

private theorem nonOneValues_ne_one {G d : Nat} (hd : d ∈ nonOneValues G) : d ≠ 1 := by
  unfold nonOneValues at hd
  rcases List.mem_cons.mp hd with rfl | hmem
  · omega
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hmem
    omega

/-- Simultaneous cover for ALL non-binary two-valued `{0, dVal}`-blocks (`dVal ≠ 1`) at any
depth `r ≥ 0` over `{1, ..., G}` (`1 ≤ G`): at most `G * (G ^ r * ((G + 1) / 2) ^ m)` words. -/
theorem deep_any_nonbinary_twoValued_word_count (G r m : Nat) (hG : 1 ≤ G) :
    ∃ words : List (List Nat),
      words.length ≤ G * (G ^ r * ((G + 1) / 2) ^ m) ∧
      ∀ a, (∀ i, i < r + m → 1 ≤ a i ∧ a i ≤ G) →
        (∃ dVal, dVal ≠ 1 ∧ ∀ j, j < m → d a r j = 0 ∨ d a r j = dVal) →
        BlockFibers.rawPrefix a (r + m) ∈ words := by
  let perVal : Nat → List (List Nat) := fun dVal =>
    (boundedPrefixes G r).flatMap
      (fun start => boundedExtensions G r (fun _ _ y => decide (y = 0 ∨ y = dVal)) start m)
  let words := (nonOneValues G).flatMap perVal
  refine ⟨words, ?_, ?_⟩
  · have hbound := flatMap_length_le (nonOneValues G) perVal (G ^ r * ((G + 1) / 2) ^ m) (by
      intro dVal hdMem
      have hd1 := nonOneValues_ne_one hdMem
      have hper := flatMap_length_le (boundedPrefixes G r)
        (fun start => boundedExtensions G r (fun _ _ y => decide (y = 0 ∨ y = dVal)) start m)
        (((G + 1) / 2) ^ m)
        (fun start _ => (boundedExtensions_spec G r m start (fun _ _ y => y = 0 ∨ y = dVal)
          (fun _ _ _ => twoValued_antiAdjacent dVal hd1)).1)
      simpa only [perVal, boundedPrefixes_length] using hper)
    simpa only [words, nonOneValues_length G hG] using hbound
  · intro a ha ⟨dVal, hd1, hblk⟩
    apply List.mem_flatMap.mpr
    by_cases hall0 : ∀ j, j < m → d a r j = 0
    · refine ⟨0, mem_nonOneValues (by omega) (by omega), ?_⟩
      apply List.mem_flatMap.mpr
      refine ⟨BlockFibers.rawPrefix a r, boundedPrefixes_mem G r a (fun i hi => ha i (by omega)), ?_⟩
      exact (boundedExtensions_spec G r m (BlockFibers.rawPrefix a r)
        (fun _ _ y => y = 0 ∨ y = 0)
        (fun _ _ _ => twoValued_antiAdjacent 0 (by omega))).2
        a rfl (fun i _ hi => ha i hi) (fun j hj => Or.inl (hall0 j hj))
    · have hex : ∃ j, j < m ∧ d a r j ≠ 0 := by
        apply Classical.byContradiction
        intro hnone
        exact hall0 (fun j hj => by
          by_cases hz : d a r j = 0
          · exact hz
          · exact False.elim (hnone ⟨j, hj, hz⟩))
      obtain ⟨j0, hj0, hne0⟩ := hex
      have hdEq : d a r j0 = dVal := by
        rcases hblk j0 hj0 with h0 | hd
        · exact False.elim (hne0 h0)
        · exact hd
      have hdLe : dVal ≤ G := by
        rw [← hdEq]
        exact cone_cap a r j0 G (fun k _ hk => (ha k (by omega)).2)
      refine ⟨dVal, mem_nonOneValues hdLe hd1, ?_⟩
      apply List.mem_flatMap.mpr
      refine ⟨BlockFibers.rawPrefix a r, boundedPrefixes_mem G r a (fun i hi => ha i (by omega)), ?_⟩
      exact (boundedExtensions_spec G r m (BlockFibers.rawPrefix a r)
        (fun _ _ y => y = 0 ∨ y = dVal)
        (fun _ _ _ => twoValued_antiAdjacent dVal hd1)).2
        a rfl (fun i _ hi => ha i hi) hblk

/-- Exact scan upper bound on `endpointFold cs x` for `x ≤ cs.sum`, sharpening `FoldInterval.scan`. -/
def scanB : List Nat → Nat → Nat
  | [], q => q
  | c :: cs, q => scanB cs (max c (q - c))

/-- Generalized `scanB` upper bound for `x ≤ max cs.sum q`. -/
theorem endpointFold_le_scanB_general (cs : List Nat) (q x : Nat)
    (hx : x ≤ max cs.sum q) : endpointFold cs x ≤ scanB cs q := by
  induction cs generalizing q x with
  | nil =>
    simp only [List.sum_nil, endpointFold, scanB] at hx ⊢
    omega
  | cons c cs ih =>
    simp only [List.sum_cons] at hx
    simp only [endpointFold, scanB]
    apply ih (max c (q - c)) (absDiff c x)
    unfold absDiff
    omega

/-- Every input `x ≤ cs.sum` folds to at most `scanB cs 0`. -/
theorem endpointFold_le_scanB (cs : List Nat) (x : Nat) (hx : x ≤ cs.sum) :
    endpointFold cs x ≤ scanB cs 0 :=
  endpointFold_le_scanB_general cs 0 x (by omega)

/-- Exact interval image of `[0, max cs.sum q]` under `endpointFold cs`: it equals `[0, scanB cs q]`. -/
theorem endpointBounds_scanB_general (cs : List Nat) (q : Nat) :
    endpointBounds cs 0 (max cs.sum q) = (0, scanB cs q) := by
  induction cs generalizing q with
  | nil => simp [endpointBounds, scanB]
  | cons c cs ih =>
    simp only [List.sum_cons, endpointBounds, scanB]
    have hlo : max (0 - c) (c - max (c + cs.sum) q) = 0 := by omega
    have hhi : max (absDiff c 0) (absDiff c (max (c + cs.sum) q)) =
        max cs.sum (max c (q - c)) := by
      unfold absDiff
      omega
    rw [hlo, hhi]
    exact ih (max c (q - c))

/-- Exact interval image of `[0, cs.sum]` under `endpointFold cs` is `[0, scanB cs 0]`. -/
theorem endpointBounds_scanB (cs : List Nat) :
    endpointBounds cs 0 cs.sum = (0, scanB cs 0) := by
  simpa using endpointBounds_scanB_general cs 0

/-- Theorem A (Exact Scan Uniqueness Threshold): above `scanB cs 0`, every target `y`
has a unique preimage under `endpointFold cs`, namely `x = y + cs.sum`. -/
theorem endpointFold_unique_above_scanB (cs : List Nat) (y : Nat) (hy : scanB cs 0 < y) :
    ∀ x, endpointFold cs x = y ↔ x = y + cs.sum := by
  intro x
  constructor
  · intro heq
    by_cases hle : x ≤ cs.sum
    · have hbd := endpointFold_le_scanB cs x hle
      omega
    · have htop := FoldInterval.endpointFold_top cs x (by omega)
      omega
  · rintro rfl
    rw [FoldInterval.endpointFold_top cs (y + cs.sum) (by omega)]
    omega

/-- Sharpness of Theorem A: for every positive target `y ≥ 1`, `x = y + cs.sum` is the unique
preimage of `y` under `endpointFold cs` if and only if `scanB cs 0 < y`. -/
theorem endpointFold_unique_iff_gt_scanB (cs : List Nat) (y : Nat) (hy : 1 ≤ y) :
    (∀ x, endpointFold cs x = y ↔ x = y + cs.sum) ↔ scanB cs 0 < y := by
  constructor
  · intro huniq
    by_cases hgt : scanB cs 0 < y
    · exact hgt
    · have himg := (endpointBounds_image cs 0 cs.sum y (Nat.zero_le _)).mp
        (by rw [endpointBounds_scanB]; omega)
      obtain ⟨x, _, hxle, hxy⟩ := himg
      have heq := (huniq x).mp hxy
      omega
  · intro hgt
    exact endpointFold_unique_above_scanB cs y hgt

end Conjecture.DeepBlockEntropy
