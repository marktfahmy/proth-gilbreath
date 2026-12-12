import Conjecture.DyadicFirewall
import Conjecture.Pascal

namespace Conjecture.BlockFibers

/-- The possible inputs of one absolute difference with output y. -/
def unfoldValue (c y : Nat) : List Nat :=
  if y=0 ∨ c<y then [c+y] else [c+y,c-y]

/-- Enumerate endpoints compatible with a finite set of allowed outputs. -/
def preimages : List Nat → List Nat → List Nat
  | [], ys => ys
  | c::cs, ys => (preimages cs ys).flatMap (unfoldValue c)

private theorem flat_length {α β : Type} (xs : List α) (f : α → List β) (k : Nat)
    (bound : ∀ x ∈ xs, (f x).length ≤ k) : (xs.flatMap f).length ≤ xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have one := bound x (by simp)
    have rest := ih (fun y hy => bound y (by simp [hy]))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

/-- Exact list of compatible raw endpoints, with at most 2^r per target. -/
theorem preimages_spec (cs ys : List Nat) :
    (∀ x, x∈preimages cs ys ↔ endpointFold cs x∈ys) ∧
      (preimages cs ys).length ≤ 2^cs.length*ys.length := by
  induction cs with
  | nil => simp [preimages, endpointFold]
  | cons c cs ih =>
    have one (x y : Nat) : x ∈ unfoldValue c y ↔ absDiff c x=y := by
      unfold unfoldValue absDiff
      split <;> simp only [List.mem_cons,List.not_mem_nil,or_false] <;> omega
    constructor
    · intro x
      simp only [preimages,List.mem_flatMap,one,ih.1,endpointFold]
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact hy
      · intro h
        exact ⟨_,h,rfl⟩
    · have bound := flat_length (preimages cs ys) (unfoldValue c) 2 (by
        intro y _
        unfold unfoldValue
        split <;> simp)
      change ((preimages cs ys).flatMap (unfoldValue c)).length ≤ _
      have cap := Nat.mul_le_mul_right 2 ih.2
      rw [List.length_cons,Nat.pow_succ]
      calc
        _ ≤ _ := bound
        _ ≤ _ := cap
        _ = _ := by ac_rfl

/-- Input rawPrefix of length n, in increasing index order. -/
def rawPrefix (a : Nat → Nat) (n : Nat) := (List.range n).map a

/-- The allowed outputs may depend on every previously exposed raw half-gap.
No knowledge of the next endpoint is supplied to the predictor. -/
def nextWords (r j : Nat) (predict : Nat → List Nat → List Nat) (p : List Nat) :
    List (List Nat) :=
  (preimages (endpointNeighbors (fun k => p[k]!) r j) (predict j p)).map
    (fun x => p++[x])

/-- The entire finite set of compatible words, extending a fixed raw rawPrefix. -/
def extensions (r : Nat) (predict : Nat → List Nat → List Nat) (start : List Nat) :
    Nat → List (List Nat)
  | 0 => [start]
  | j+1 => (extensions r predict start j).flatMap (nextWords r j predict)

/-- Simultaneous inverse count for overlapping cones. Even an adaptive list
of K targets per step allows at most (2^r K)^m complete continuations. -/
theorem adaptive_block_fibers (r m K : Nat) (start : List Nat)
    (predict : Nat → List Nat → List Nat)
    (budget : ∀ j p, j<m → (predict j p).length ≤ K) :
    (extensions r predict start m).length ≤ (2^r*K)^m ∧
    ∀ a, rawPrefix a r = start →
      (∀ j, j<m → d a r j ∈ predict j (rawPrefix a (r+j))) →
      rawPrefix a (r+m) ∈ extensions r predict start m := by
  induction m with
  | zero => simp [extensions]
  | succ m ih =>
    obtain ⟨size,covered⟩ := ih (fun j p hj => budget j p (by omega))
    constructor
    · have cap := flat_length (extensions r predict start m) (nextWords r m predict)
          (2^r*K) (by
        intro p _
        simp only [nextWords,List.length_map]
        have bound := (preimages_spec (endpointNeighbors (fun k => p[k]!) r m) (predict m p)).2
        rw [endpointNeighbors_length] at bound
        exact Nat.le_trans bound (Nat.mul_le_mul_left _ (budget m p (by omega))))
      exact Nat.le_trans cap (Nat.mul_le_mul_right _ size)
    · intro a head accepted
      let p := rawPrefix a (r+m)
      have found := covered a head (fun j hj => accepted j (by omega))
      have same (j : Nat) (hj : j < r+m) : p[j]! = a j := by
        simp [p,rawPrefix,hj]
      have eq := difference_eq_endpointFold (a:=fun k => p[k]!) (b:=a) r m
        (fun j _ hj => (same j (by omega)).symm)
      apply List.mem_flatMap.mpr
      refine ⟨p,found,List.mem_map.mpr ⟨a (m+r),?_,?_⟩⟩
      · apply (preimages_spec _ _).1 _ |>.mpr
        rw [←eq]
        exact accepted m (by omega)
      · rw [show r+(m+1)=(r+m)+1 by omega]
        simp [p,rawPrefix,List.range_succ, Nat.add_comm m r]

private def raiseFirst : List Nat → List Nat
  | [] => []
  | x::xs => (x+1)::xs

/-- All positive gap prefixes of length r and total span at most H. -/
def positivePrefixes : Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | 0, _+1 => []
  | H+1, r+1 => ((positivePrefixes H r).map (1::·)) ++
      ((positivePrefixes H (r+1)).map raiseFirst)

private theorem span_prefix_length (H r : Nat) :
    (positivePrefixes H r).length=binomial H r := by
  induction H generalizing r with
  | zero => cases r <;> rfl
  | succ H ih =>
    cases r with
    | zero => rfl
    | succ r => simp [positivePrefixes,binomial,ih]

private theorem span_prefix_mem (H : Nat) (xs : List Nat)
    (pos : ∀ x∈xs, 0<x) (span : xs.sum≤H) : xs∈positivePrefixes H xs.length := by
  induction H generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [positivePrefixes]
    | cons x xs => have := pos x (by simp); simp at span; omega
  | succ H ih =>
    cases xs with
    | nil => simp [positivePrefixes]
    | cons x xs =>
      simp only [List.length_cons,positivePrefixes,List.mem_append,List.mem_map]
      have good : ∀ y∈xs, 0<y := fun y hy => pos y (by simp [hy])
      have hx := pos x (by simp)
      simp only [List.sum_cons] at span
      by_cases one : x=1
      · subst x
        exact Or.inl ⟨xs,ih xs good (by omega),rfl⟩
      · let ys := (x-1)::xs
        have valid : ys ∈ positivePrefixes H (xs.length+1) := ih ys (by
          intro y hy
          rcases List.mem_cons.mp hy with eq|mem
          · omega
          · exact good _ mem) (by change x-1+xs.sum≤H; omega)
        exact Or.inr ⟨ys,valid,by dsimp [ys,raiseFirst]; rw [show x-1+1=x by omega]⟩

/-- A joint cover allowing every positive prefix whose total span is at most H.
Its binomial factor is important when the depth grows with the prime scale. -/
theorem truncated_block_fibers (r m K H : Nat) (predict : Nat → List Nat → List Nat)
    (budget : ∀ j p, j<m → (predict j p).length≤K) :
    ∃ words : List (List Nat), words.length ≤ binomial H r*(2^r*K)^m ∧
      ∀ a, (∀ i, i<r → 0<a i) → (rawPrefix a r).sum≤H →
        (∀ j, j<m → d a r j∈predict j (rawPrefix a (r+j))) →
        rawPrefix a (r+m)∈words := by
  let words := (positivePrefixes H r).flatMap (fun p => extensions r predict p m)
  refine ⟨words,?_,?_⟩
  · have bound := flat_length (positivePrefixes H r) (fun p => extensions r predict p m)
      ((2^r*K)^m) (fun p _ => (adaptive_block_fibers r m K p predict budget).1)
    simpa only [words,span_prefix_length] using bound
  · intro a pos span good
    apply List.mem_flatMap.mpr
    have mem := span_prefix_mem H (rawPrefix a r) (by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      exact pos _ (List.mem_range.mp hi)) span
    refine ⟨_,by simpa [rawPrefix] using mem,?_⟩
    exact (adaptive_block_fibers r m K (rawPrefix a r) predict budget).2 a rfl good

end Conjecture.BlockFibers
