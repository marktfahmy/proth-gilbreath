import Conjecture.BlockFibers

namespace Conjecture.PrimeCensus

open BlockFibers

/-- Raw half-gaps of consecutive canonical odd primes beginning at p_(i+1). -/
def primeWord (i m : Nat) : List Nat := rawPrefix (fun j => h1 (i+j)) m

/-- All bases in [X,X+Y) whose translated partial sums are prime.
Extra primes between the selected sites are allowed in this majorant. -/
def primeTranslations (X Y : Nat) (w : List Nat) : List Nat :=
  ((List.range Y).map (X+·)).filter fun a =>
    (List.range (w.length+1)).all fun t => decide (IsPrime (a+2*(w.take t).sum))

private theorem gap (i : Nat) : 0<h1 i ∧ nthPrime (i+2)=nthPrime (i+1)+2*h1 i := by
  have e := prime_tail_half 0 i
  have lt := nthPrime_lt_succ (i+1)
  change absDiff (nthPrime (i+1)) (nthPrime (i+2))=2*h1 i at e
  change nthPrime (i+1)<nthPrime (i+2) at lt
  unfold absDiff at e
  omega

private theorem prefix_span (i t : Nat) :
    nthPrime (i+1+t)=nthPrime (i+1)+2*(primeWord i t).sum := by
  induction t with
  | zero => simp [primeWord,rawPrefix]
  | succ t ih =>
    have eq := (gap (i+t)).2
    rw [show i+t+2=i+1+(t+1) by omega,show i+t+1=i+1+t by omega,ih] at eq
    simpa [primeWord,rawPrefix,List.range_succ,Nat.mul_add,Nat.add_assoc] using eq

private theorem member_tuple (X Y i m : Nat) (lb : X≤nthPrime (i+1)) (ub : nthPrime (i+1)<X+Y) :
    nthPrime (i+1)∈primeTranslations X Y (primeWord i m) := by
  apply List.mem_filter.mpr
  constructor
  · exact List.mem_map.mpr ⟨nthPrime (i+1)-X,List.mem_range.mpr (by omega),by omega⟩
  · apply List.all_eq_true.mpr
    intro j hj
    have bound := List.mem_range.mp hj
    have le : j≤m := by simpa [primeWord,rawPrefix] using (Nat.le_of_lt_succ bound)
    have eq : (primeWord i m).take j=primeWord i j := by
      simp only [primeWord,rawPrefix,←List.map_take,List.take_range,Nat.min_eq_left le]
    apply decide_eq_true
    rw [eq,←prefix_span]
    exact nthPrime_prime _

private theorem read_block (i r j : Nat) :
    d (fun t => h1 (i+t)) r j = h r (i+j) := by
  induction r generalizing j with
  | zero => rfl
  | succ r ih =>
    change absDiff _ _=absDiff _ _
    rw [ih j,ih (j+1)]
    rfl

/-- Count distinct starting indices using only translated prime tuples in the
physical interval of starting primes. Every term in the sum comes from a word
actually realized by an accepted consecutive window. -/
theorem prime_window_tuple_cover (X Y r m K H : Nat) (starts : List Nat)
    (pred : Nat → List Nat → List Nat) (distinct : starts.Nodup)
    (budget : ∀ j p, j<m → (pred j p).length≤K)
    (loc : ∀ i∈starts, X≤nthPrime (i+1) ∧ nthPrime (i+1)<X+Y)
    (span : ∀ i∈starts, nthPrime (i+1+r)-nthPrime (i+1)≤2*H)
    (accept : ∀ i∈starts, ∀ j, j<m → h r (i+j)∈pred j (primeWord i (r+j))) :
    ∃ words : List (List Nat), words.length ≤ binomial H r*(2^r*K)^m ∧
      (∀ w∈words, ∃ i∈starts, primeWord i (r+m)=w) ∧
      starts.length ≤ (words.map fun w => (primeTranslations X Y w).length).sum := by
  obtain ⟨all,sz,cover⟩ := truncated_block_fibers r m K H pred budget
  let words := all.filter fun w => w∈starts.map (fun i => primeWord i (r+m))
  have realized (w : List Nat) (hw : w∈words) :
      ∃ i∈starts, primeWord i (r+m)=w :=
    List.mem_map.mp (of_decide_eq_true (List.mem_filter.mp hw).2)
  have goes (i : Nat) (hi : i∈starts) : primeWord i (r+m) ∈ words := by
    apply List.mem_filter.mpr
    refine ⟨cover _ (fun j _ => (gap (i+j)).1) ?_ ?_,decide_eq_true (List.mem_map.mpr ⟨i,hi,rfl⟩)⟩
    · have bound := span i hi
      rw [prefix_span] at bound
      change (primeWord i r).sum≤H
      omega
    · intro j hj
      rw [read_block]
      exact accept i hi j hj
  have keys : (starts.map (fun i => nthPrime (i+1))).Nodup := by
    apply distinct.map
    intro a b ne eq
    by_cases h : a<b
    · have := nthPrime_strict (show a+1<b+1 by omega)
      omega
    · have := nthPrime_strict (show b+1<a+1 by omega)
      omega
  have sub : starts.map (fun i => nthPrime (i+1)) ⊆ words.flatMap (primeTranslations X Y) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    exact List.mem_flatMap.mpr ⟨_,goes i hi,member_tuple X Y i (r+m) (loc i hi).1 (loc i hi).2⟩
  refine ⟨words,Nat.le_trans (List.length_filter_le ..) sz,realized,?_⟩
  simpa [List.length_flatMap] using keys.length_le_of_subset sub

/-- A per-pattern bound on prime translates yields an explicit canonical
census. No probabilistic independence or tuple asymptotic enters this step. -/
theorem prime_window_census (X Y r m K H B : Nat) (starts : List Nat)
    (pred : Nat → List Nat → List Nat) (distinct : starts.Nodup)
    (budget : ∀ j p, j<m → (pred j p).length≤K)
    (loc : ∀ i∈starts, X≤nthPrime (i+1) ∧ nthPrime (i+1)<X+Y)
    (span : ∀ i∈starts, nthPrime (i+1+r)-nthPrime (i+1)≤2*H)
    (accept : ∀ i∈starts, ∀ j, j<m → h r (i+j)∈pred j (primeWord i (r+j)))
    (tuples : ∀ i∈starts, (primeTranslations X Y (primeWord i (r+m))).length ≤ B) :
    starts.length ≤ (binomial H r*(2^r*K)^m)*B := by
  obtain ⟨w,sz,realized,cover⟩ := prime_window_tuple_cover X Y r m K H starts pred distinct
    budget loc span accept
  let count := fun word => (primeTranslations X Y word).length
  have bound : ∀ word∈w, count word≤B := by
    intro word hw
    obtain ⟨i,hi,rfl⟩ := realized word hw
    exact tuples i hi
  have total (ws : List (List Nat)) (small : ∀ word∈ws, count word≤B) :
      (ws.map count).sum ≤ ws.length*B := by
    induction ws with
    | nil => simp
    | cons w ws ih =>
      have a := small w (by simp)
      have b := ih (fun word hw => small _ (by simp [hw]))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  exact Nat.le_trans cover (Nat.le_trans (total w bound) (Nat.mul_le_mul_right B sz))

end Conjecture.PrimeCensus
