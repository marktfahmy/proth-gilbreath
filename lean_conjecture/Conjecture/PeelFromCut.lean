import Conjecture.SortedPeel

namespace Conjecture.PeelFromCut
open SortedPeel GreedyFootprint

/-- Left endpoint after all the specified deletions. -/
def start : Nat → List Nat → Nat
  | i, [] => i
  | i, x::xs => start (i+x%2) xs

private theorem inside (i : Nat) (xs : List Nat) :
    i ≤ start i xs ∧ start i xs ≤ i+xs.length := by
  induction xs generalizing i with
  | nil => simp [start]
  | cons x xs ih =>
    rw [start,List.length_cons]
    have := ih (i+x%2)
    omega

/-- A list of tests at depth r determines the raw word once the remaining
r letters are given. No independence among the derived entries is required. -/
theorem recover (a b : Nat → Nat) (r i : Nat) (xs : List Nat)
    (big : ∀ x ∈ xs, 4 ≤ x)
    (ta : Tests (d a r) i xs) (tb : Tests (d b r) i xs)
    (near : ∀ j, i ≤ j → j < i+xs.length+r → absDiff (a j) (b j) ≤ 1)
    (seed : ∀ t, t < r → a (start i xs+t) = b (start i xs+t)) :
    ∀ j, i ≤ j → j < i+xs.length+r → a j=b j := by
  induction xs generalizing i with
  | nil =>
    intro j l h
    simp only [List.length_nil] at h
    have z := seed (j-i) (by omega)
    rwa [start,show i+(j-i)=j by omega] at z
  | cons x xs ih =>
    rw [List.length_cons] at near ⊢
    have bit : x%2 ≤ 1 := by omega
    have head := big x (by simp)
    have rest := ih (i+x%2) (fun y h => big y (by simp [h])) ta.2 tb.2
      (fun j l h => near j (by omega) (by omega)) seed
    have A := ta.1
    have B := tb.1
    rw [← d_restart] at A B
    intro j l h
    have neq := endpoint_separation a b (r+xs.length) i (x%2) (x/2) bit
      (by omega) A B (fun u lo hi => rest u lo (by omega)) j l (by omega)
    have := near j l h
    unfold absDiff at *
    omega

private def seedCode (a lo : Nat → Nat) (u : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => 2*seedCode a lo u t + (a (u+t)-lo (u+t))

private theorem seed_bound (a lo : Nat → Nat) (u r : Nat)
    (b : ∀ t, t < r → a (u+t) ≤ lo (u+t)+1) :
    seedCode a lo u r < 2^r := by
  induction r with
  | zero => simp [seedCode]
  | succ r ih =>
    rw [seedCode,Nat.pow_succ]
    have := ih (fun t h => b t (by omega))
    have := b r (by omega)
    omega

private theorem seed_same (a b lo : Nat → Nat) (u r : Nat)
    (A : ∀ t, t < r → lo (u+t) ≤ a (u+t) ∧ a (u+t) ≤ lo (u+t)+1)
    (B : ∀ t, t < r → lo (u+t) ≤ b (u+t) ∧ b (u+t) ≤ lo (u+t)+1)
    (eq : seedCode a lo u r = seedCode b lo u r) :
    ∀ t, t < r → a (u+t) = b (u+t) := by
  induction r with
  | zero => intro t h; omega
  | succ r ih =>
    rw [seedCode, seedCode] at eq
    have ha := A r (by omega)
    have hb := B r (by omega)
    intro t h
    by_cases e : t=r
    · subst t; omega
    · exact ih (fun s hs => A s (by omega)) (fun s hs => B s (by omega))
        (by omega) t (by omega)

/-- The entropy cost at any restart is the sorted list at its own cap
and exactly r extra binary choices in the raw input. -/
theorem cover (lo : Nat → Nat) (r n i H : Nat) :
    ∃ reps : List (Nat → Nat),
      reps.length = binomial (n+1+(2*H-3)) (n+1) * 2^r ∧
      ∀ a : Nat → Nat, (∀ j, i ≤ j → j ≤ i+r+n → lo j ≤ a j ∧ a j ≤ lo j+1) →
        2 ≤ d a (r+n) i → d a r (leaf (d a r) n i) ≤ H →
        ∃ b ∈ reps, ∀ j, i ≤ j → j ≤ i+r+n → a j = b j := by
  classical
  let good (xs : List Nat) (v : Nat) (a : Nat → Nat) :=
    Tests (d a r) i xs ∧ seedCode a lo (start i xs) r = v ∧
      ∀ j, i ≤ j → j ≤ i+r+n → lo j ≤ a j ∧ a j ≤ lo j+1
  let rep (xs : List Nat) (v : Nat) :=
    if h : ∃ a, good xs v a then Classical.choose h else lo
  let group (xs : List Nat) := (List.range (2^r)).map (rep xs)
  have size (ws : List (List Nat)) : (ws.flatMap group).length = ws.length * 2^r := by
    induction ws with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul]
      simp [group, Nat.add_comm]
  refine ⟨(words 4 (2*H-3) (n+1)).flatMap group, by rw [size,words_count], ?_⟩
  intro a box bad src
  rw [d_restart] at bad
  obtain ⟨xs,mem,len,ord,ta⟩ := list_cover (d a r) n i H bad src
  have pos := inside i xs
  let v := seedCode a lo (start i xs) r
  have bound : v < 2^r := seed_bound _ _ _ _ (fun t h => (box _ (by omega) (by omega)).2)
  have ex : ∃ a, good xs v a := ⟨a,ta,rfl,box⟩
  have ok : good xs v (rep xs v) := by
    unfold rep
    rw [dite_eq_left ex]
    exact Classical.choose_spec ex
  have all (ys : List Nat) (k : Nat) (o : Ordered (2*H+2) k ys) :
      ∀ x ∈ ys, k ≤ x := by
    induction ys generalizing k with
    | nil => simp
    | cons y ys ih =>
      intro x mem
      rcases List.mem_cons.mp mem with rfl | m
      · exact o.1
      · exact Nat.le_trans o.1 (ih y o.2.2 x m)
  refine ⟨rep xs v, List.mem_flatMap.mpr ⟨xs,mem,
    List.mem_map.mpr ⟨v,List.mem_range.mpr bound,rfl⟩⟩, ?_⟩
  intro j l h
  apply recover a (rep xs v) r i xs (all _ _ ord) ta ok.1 _ _ j l (by omega)
  · intro u lu hu
    have := box u lu (by omega)
    have := ok.2.2 u lu (by omega)
    unfold absDiff
    omega
  · exact seed_same a (rep xs v) lo (start i xs) r
      (fun t ht => box _ (by omega) (by omega))
      (fun t ht => ok.2.2 _ (by omega) (by omega)) ok.2.1.symm

end Conjecture.PeelFromCut
