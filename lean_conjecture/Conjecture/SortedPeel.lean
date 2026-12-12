import Conjecture.GreedyFootprint
import Conjecture.Obstructions
import Conjecture.Pascal

namespace Conjecture.SortedPeel
open GreedyFootprint

/-- The label 2q removes the right endpoint and 2q+1 removes the left.
Each test uses the tip of the interval *before* removal. -/
def Tests (a : Nat → Nat) : Nat → List Nat → Prop
  | _, [] => True
  | i, k :: ks => k / 2 ∣ d a ks.length i ∧ Tests a (i + k%2) ks

/-- Increasing with repetitions, in the half-open interval [lo,hi). -/
def Ordered (hi : Nat) : Nat → List Nat → Prop
  | _, [] => True
  | lo, k :: ks => lo ≤ k ∧ k < hi ∧ Ordered hi k ks

private theorem lower {hi lo k : Nat} {ks : List Nat}
    (le : lo ≤ k) (h : Ordered hi k ks) : Ordered hi lo ks := by
  cases ks with
  | nil => trivial
  | cons y ys => exact ⟨Nat.le_trans le h.1, h.2⟩

private theorem diamond {q x y : Nat} (hx : q ∣ x) (ht : q ∣ absDiff x y) :
    q ∣ y := by
  unfold absDiff at ht
  by_cases h : x ≤ y
  · rw [Nat.sub_eq_zero_of_le h, Nat.zero_add] at ht
    simpa only [Nat.sub_add_cancel h] using Nat.dvd_add ht hx
  · have le : y ≤ x := by omega
    rw [Nat.sub_eq_zero_of_le le, Nat.add_zero] at ht
    exact (Nat.dvd_sub_iff_right le hx).mp ht

/-- Insert a new outer test. A direction inversion within a single
divisor can be exchanged by the diamond rule. -/
private theorem insert_test (a : Nat → Nat) (x hi : Nat) (xs : List Nat)
    (hx : x < hi) (i : Nat) (hord : Ordered hi (2*(x/2)) xs)
    (ht : x/2 ∣ d a xs.length i) (hrest : Tests a (i+x%2) xs) :
    ∃ ys, ys.length = xs.length + 1 ∧ Ordered hi (2*(x/2)) ys ∧ Tests a i ys := by
  induction xs generalizing i with
  | nil => exact ⟨[x], rfl, ⟨by omega, hx, trivial⟩, ht, trivial⟩
  | cons y ys ih =>
    obtain ⟨lo, _, tail⟩ := hord
    by_cases le : x ≤ y
    · exact ⟨x :: y :: ys, rfl, ⟨by omega, hx, le, by omega, tail⟩, ht, hrest⟩
    have sy : y%2 = 0 := by omega
    have sx : x%2 = 1 := by omega
    have eq : y/2 = x/2 := by omega
    have base : 2*(x/2) = y := by omega
    simp only [Tests, sx, sy, Nat.add_zero, eq] at hrest
    have out := ht
    rw [List.length_cons, d, show absDiff (d a ys.length i) (d a ys.length (i+1)) =
        absDiff (d a ys.length (i+1)) (d a ys.length i) by unfold absDiff; omega] at out
    have left := diamond hrest.1 out
    obtain ⟨zs, len, ord, ok⟩ := ih i (base ▸ tail) left (by rw [sx]; exact hrest.2)
    refine ⟨y :: zs, by simp [len], ⟨lo, by omega, by rw [← base]; exact ord⟩, ?_⟩
    simp only [Tests, sy, Nat.add_zero, eq, len]
    exact ⟨ht, ok⟩

/-- Every cone with tip at least two has a monotone list of divisibility
tests. Its alphabet ends at twice the selected source plus one. -/
theorem sorted_peeling (a : Nat → Nat) (n i : Nat) (bad : 2 ≤ d a n i) :
    ∃ ks : List Nat, ks.length = n+1 ∧
      Ordered (2*a (leaf a n i)+2) (2*d a n i) ks ∧ Tests a i ks := by
  induction n generalizing i with
  | zero =>
    exact ⟨[2*a i], rfl, ⟨Nat.le_refl _, by simp [leaf], trivial⟩,
      by simp [Tests, d]⟩
  | succ n ih =>
    let q := d a (n+1) i
    let hi := 2*a (leaf a (n+1) i)+2
    have upper : q ≤ a (leaf a (n+1) i) := (leaf_bounds a (n+1) i).2.2
    have choose : ∃ x, x/2 = q ∧ q ≤ d a n (i+x%2) ∧
        leaf a (n+1) i = leaf a n (i+x%2) := by
      rw [leaf]
      split
      · exact ⟨2*q, by omega, by simp [q, d, absDiff]; omega, by simp⟩
      · exact ⟨2*q+1, by omega, by rw [show (2*q+1)%2=1 by omega]; unfold q; rw [d]; unfold absDiff; omega,
          by rw [show (2*q+1)%2=1 by omega]⟩
    obtain ⟨x, eq, ge, same⟩ := choose
    obtain ⟨xs, len, ord, ok⟩ := ih (i+x%2) (Nat.le_trans bad ge)
    have bound : x < hi := by unfold hi; omega
    have ord' : Ordered hi (2*(x/2)) xs := by
      unfold hi
      rw [same]
      exact lower (by omega) ord
    obtain ⟨ys, ly, oy, ty⟩ := insert_test a x hi xs bound i ord'
      (by rw [len, eq]; exact Nat.dvd_refl _) ok
    rw [eq] at oy
    exact ⟨ys, by omega, oy, ty⟩


private theorem unit_change (a b : Nat → Nat) (s i u : Nat) (bit : u ≤ 1)
    (same : ∀ j, i+u ≤ j → j < i+u+s → a j = b j)
    (diff : ∃ j, i ≤ j ∧ j ≤ i+s ∧ absDiff (a j) (b j) = 1) :
    absDiff (d a s i) (d b s i) = 1 := by
  induction s generalizing i with
  | zero =>
    obtain ⟨j, l, h, z⟩ := diff
    rwa [show j = i by omega] at z
  | succ s ih =>
    obtain ⟨j, l, h, z⟩ := diff
    have out : j < i+u ∨ i+u+(s+1) ≤ j := by
      apply Classical.byContradiction
      intro here
      rw [same j (by omega) (by omega)] at z
      unfold absDiff at z
      omega
    simp only [d]
    by_cases left : u = 1
    · have eq : d a s (i+1) = d b s (i+1) :=
        Obstruction.triangle_congr s (i+1) (fun t lt ht => same t (by omega) (by omega))
      have one := ih i (fun t lt ht => same t lt (by omega)) ⟨j, l, by omega, z⟩
      rw [eq]
      unfold absDiff at *
      omega
    · have eq : d a s i = d b s i :=
        Obstruction.triangle_congr s i (fun t lt ht => same t (by omega) (by omega))
      have one := ih (i+1) (fun t lt ht => same t (by omega) (by omega))
        ⟨j, by omega, by omega, z⟩
      rw [eq]
      unfold absDiff at *
      omega

/-- For a fixed inner interval, each new test permits a 2-separated set
of values at the remaining endpoint, in either orientation. -/
theorem endpoint_separation (a b : Nat → Nat) (s i u q : Nat) (bit : u ≤ 1)
    (large : 2 ≤ q) (ta : q ∣ d a s i) (tb : q ∣ d b s i)
    (same : ∀ j, i+u ≤ j → j < i+u+s → a j = b j) :
    ∀ j, i ≤ j → j ≤ i+s → absDiff (a j) (b j) ≠ 1 := by
  intro j l h eq
  have one := unit_change a b s i u bit same ⟨j, l, h, eq⟩
  have div : q ∣ absDiff (d a s i) (d b s i) :=
    Nat.dvd_add (Nat.dvd_sub ta tb) (Nat.dvd_sub tb ta)
  rw [one] at div
  have := Nat.le_of_dvd (by decide : 0 < 1) div
  omega

/-- One test word identifies at most one input in any product of adjacent pairs. -/
theorem decode (a b : Nat → Nat) (i : Nat) (ks : List Nat)
    (big : ∀ x ∈ ks, 4 ≤ x)
    (ta : Tests a i ks) (tb : Tests b i ks)
    (near : ∀ j, i ≤ j → j < i+ks.length → absDiff (a j) (b j) ≤ 1) :
    ∀ j, i ≤ j → j < i+ks.length → a j = b j := by
  induction ks generalizing i with
  | nil => simp; intro j l h; omega
  | cons k ks ih =>
    have bit : k%2 ≤ 1 := by omega
    have head := big k (by simp)
    rw [List.length_cons] at near
    have inner := ih (i+k%2) (fun x hx => big x (by simp [hx])) ta.2 tb.2
      (fun j l h => near j (by omega) (by omega))
    intro j l h
    rw [List.length_cons] at h
    have sep := endpoint_separation a b ks.length i (k%2) (k/2) bit (by omega)
      ta.1 tb.1 inner j l (by omega)
    have dist := near j l h
    unfold absDiff at *
    omega

/-- All monotone words of length n on the inclusive alphabet lo through lo+w. -/
def words : Nat → Nat → Nat → List (List Nat)
  | _, _, 0 => [[]]
  | lo, 0, n+1 => [List.replicate (n+1) lo]
  | lo, w+1, n+1 => ((words lo (w+1) n).map (lo :: ·)) ++ words (lo+1) w (n+1)
termination_by _ w n => w+n

theorem words_count (lo w n : Nat) : (words lo w n).length = binomial (n+w) n := by
  induction w generalizing lo n with
  | zero =>
    induction n with
    | zero => simp [words, binomial]
    | succ n ih =>
      have outside (m k : Nat) (h : m < k) : binomial m k = 0 := by
        induction m generalizing k with
        | zero => cases k <;> simp_all [binomial]
        | succ m rec =>
          cases k with
          | zero => omega
          | succ k => rw [binomial, rec k (by omega), rec (k+1) (by omega)]
      have last : binomial n n = 1 := by
        cases n <;> simp [words] at ih <;> exact ih.symm
      simp [words, binomial, last, outside n (n+1) (by omega)]
  | succ w ih =>
    induction n with
    | zero => simp [words, binomial]
    | succ n rec =>
      rw [words, List.length_append, List.length_map, rec, ih]
      rw [show n+1+(w+1) = n+(w+1)+1 by omega, binomial, show n+1+w = n+(w+1) by omega]

private theorem words_mem (ks : List Nat) (lo w : Nat)
    (ord : Ordered (lo+w+1) lo ks) : ks ∈ words lo w ks.length := by
  induction w generalizing lo ks with
  | zero =>
    have eq : ks = List.replicate ks.length lo := by
      induction ks with
      | nil => rfl
      | cons x xs ih =>
        have e : x=lo := by have := ord.1; have := ord.2.1; omega
        subst x
        rw [List.length_cons, List.replicate_succ]
        exact congrArg (lo :: ·) (ih ord.2.2)
    cases ks with
    | nil => simp [words]
    | cons k ks => rw [List.length_cons, words]; exact List.mem_singleton.mpr eq
  | succ w ih =>
    induction ks with
    | nil => simp [words]
    | cons k ks rec =>
      rw [List.length_cons, words]
      by_cases eq : k = lo
      · subst k
        exact List.mem_append_left _ (List.mem_map.mpr ⟨ks, rec ord.2.2, rfl⟩)
      · have low := ord.1
        have o : Ordered (lo+1+w+1) (lo+1) (k :: ks) := by
          rw [show lo+1+w+1 = lo+(w+1)+1 by omega]
          exact ⟨by omega, ord.2⟩
        exact List.mem_append_right _ (ih _ _ o)


/-- A list fixed before seeing the input covers every bad cone with
selected raw source at most H. Each position is charged once. -/
theorem list_cover (a : Nat → Nat) (n i H : Nat)
    (bad : 2 ≤ d a n i) (src : a (leaf a n i) ≤ H) :
    ∃ ks ∈ words 4 (2*H-3) (n+1), ks.length = n+1 ∧
      Ordered (2*H+2) 4 ks ∧ Tests a i ks := by
  obtain ⟨ks, len, ord, tests⟩ := sorted_peeling a n i bad
  have widen (xs : List Nat) (k l h : Nat) (le : l ≤ h) (o : Ordered l k xs) :
      Ordered h k xs := by
    induction xs generalizing k with
    | nil => trivial
    | cons y ys ih => exact ⟨o.1, Nat.lt_of_lt_of_le o.2.1 le, ih y o.2.2⟩
  have big : Ordered (2*H+2) 4 ks := lower (by omega : 4 ≤ 2*d a n i)
    (widen _ _ _ _ (by omega) ord)
  refine ⟨ks, ?_, len, big, tests⟩
  rw [← len]
  apply words_mem
  have := (leaf_bounds a n i).2.2
  rwa [show 4+(2*H-3)+1 = 2*H+2 by omega]

/-- In each box of adjacent pairs there is a list of at most
binomial (n+1+2H-3) (n+1) representatives for all offending inputs.
Only the selected source is capped. -/
theorem pair_box_cover (lo : Nat → Nat) (n i H : Nat) :
    ∃ reps : List (Nat → Nat), reps.length = binomial (n+1+(2*H-3)) (n+1) ∧
      ∀ a : Nat → Nat, (∀ j, i ≤ j → j ≤ i+n → lo j ≤ a j ∧ a j ≤ lo j+1) →
        2 ≤ d a n i → a (leaf a n i) ≤ H →
        ∃ b ∈ reps, ∀ j, i ≤ j → j ≤ i+n → a j = b j := by
  classical
  let good (ks : List Nat) (a : Nat → Nat) := Tests a i ks ∧
    ∀ j, i ≤ j → j ≤ i+n → lo j ≤ a j ∧ a j ≤ lo j+1
  let rep (ks : List Nat) := if h : ∃ a, good ks a then Classical.choose h else lo
  refine ⟨(words 4 (2*H-3) (n+1)).map rep, by rw [List.length_map, words_count], ?_⟩
  intro a box bad src
  obtain ⟨ks, mem, len, ord, ta⟩ := list_cover a n i H bad src
  have witness : ∃ a, good ks a := ⟨a, ta, box⟩
  have ok : good ks (rep ks) := by
    unfold rep
    rw [dite_eq_left witness]
    exact Classical.choose_spec witness
  have all (xs : List Nat) (k : Nat) (o : Ordered (2*H+2) k xs) :
      ∀ x ∈ xs, k ≤ x := by
    induction xs generalizing k with
    | nil => simp
    | cons y ys ih =>
      intro x mem
      rcases List.mem_cons.mp mem with rfl | m
      · exact o.1
      · exact Nat.le_trans o.1 (ih y o.2.2 x m)
  refine ⟨rep ks, List.mem_map.mpr ⟨ks, mem, rfl⟩, ?_⟩
  intro j l h
  apply decode a (rep ks) i ks (all _ _ ord) ta ok.1 _ j l (by omega)
  intro t low high
  have := box t low (by omega)
  have that := ok.2 t low (by omega)
  unfold absDiff
  omega

end Conjecture.SortedPeel
