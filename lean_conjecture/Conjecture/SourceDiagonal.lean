import Conjecture.MersenneBlocks
import Conjecture.DiagonalProjection
import Conjecture.DiagonalDivergence
import Conjecture.GreedyFootprint
import Conjecture.SourceEscape

namespace Conjecture.SourceDiagonal

open DiagonalProjection

/-- Coordinates, and a list containing every left move and every odd sibling
of a right move. Its length is bounded by the number of left moves plus the
parity toll. -/
private theorem path_marks {a : Nat → Nat} {S i j c : Nat}
    (path : TollPath a S i j c) :
    ∃ p : Nat → Nat, ∃ marks : List Nat,
      p 0 = j ∧ p S = i ∧
      (∀ t < S, p t = p (t+1) ∨ p t = p (t+1)+1) ∧
      (∀ t < S, t ∉ marks → p t = p (t+1)+1 ∧ bitRow a t (p (t+1)) = 0) ∧
      marks.length ≤ S+i-j+c := by
  induction path with
  | leaf i =>
    exact ⟨fun _ => i, [], rfl, rfl, by omega, by omega, by simp⟩
  | @left s i j c path ih =>
    obtain ⟨p,marks,hbot,htop,moves,clean,count⟩ := ih
    let q : Nat → Nat := fun t => if t=s+1 then i else p t
    have bounds := path_endpoint path
    refine ⟨q,s::marks,by simpa [q],by simp [q],?_,?_,?_⟩
    · intro t ht
      by_cases atTop : t=s
      · subst t
        left
        simp [q,htop]
      · have old := moves t (by omega)
        simpa [q,show t≠s+1 by omega,show t≠s by omega] using old
    · intro t ht hmem
      have oldt : t<s := by simp at hmem; omega
      have old := clean t oldt (by simp at hmem; exact hmem.2)
      simpa [q,show t≠s+1 by omega,show t≠s by omega] using old
    · simp only [List.length_cons]
      omega
  | @right s i j c path ih =>
    obtain ⟨p,marks,hbot,htop,moves,clean,count⟩ := ih
    let q : Nat → Nat := fun t => if t=s+1 then i else p t
    let extra := if bitRow a s i = 1 then [s] else []
    have oddcap : bitRow a s i ≤ 1 := by rw [bitRow_exact]; omega
    have bounds := path_endpoint path
    refine ⟨q,extra++marks,by simpa [q],by simp [q],?_,?_,?_⟩
    · intro t ht
      by_cases atTop : t=s
      · subst t
        right
        simp [q,htop]
      · have old := moves t (by omega)
        simpa [q,show t≠s+1 by omega,show t≠s by omega] using old
    · intro t ht hmem
      by_cases atTop : t=s
      · subst t
        have noOdd : bitRow a s i ≠ 1 := by
          intro one
          simp [extra,one] at hmem
        have zero : bitRow a s i = 0 := by omega
        simp [q,htop,zero]
      · have old := clean t (by omega) (by simp at hmem; exact hmem.2)
        simpa [q,show t≠s+1 by omega,show t≠s by omega] using old
    · have elen : extra.length ≤ bitRow a s i := by
        by_cases odd : bitRow a s i = 1 <;> simp [extra,odd]
      rw [List.length_append]
      omega

private theorem path_delta (p : Nat → Nat) (S : Nat)
    (moves : ∀ t < S, p t = p (t+1) ∨ p t = p (t+1)+1)
    (t L : Nat) (fit : t+L ≤ S) :
    p (t+L) ≤ p t ∧ p t ≤ p (t+L)+L := by
  induction L with
  | zero => simp
  | succ L ih =>
    have old := ih (by omega)
    rcases moves (t+L) (by omega) with mv | mv <;>
      rw [show t+(L+1)=t+L+1 by omega] <;> omega

private theorem right_even_edge (a p : Nat → Nat) (t L : Nat)
    (clean : ∀ k < L, p (t+k)=p (t+k+1)+1 ∧ bitRow a (t+k) (p (t+k+1))=0) :
    edgeOnes (d a t) L (p (t+L)) = 0 := by
  induction L with
  | zero => rfl
  | succ L ih =>
    have old := ih (fun k hk => clean k (by omega))
    obtain ⟨pos,odd⟩ := clean L (by omega)
    rw [show t+(L+1)=t+L+1 by omega, edgeOnes, ←pos,old,
      bitRow_exact,←d_restart,←bitRow_exact,odd]

/-- Every odd target on the diagonal immediately preceding the source lies
within the backward window of a mark on the chosen path. -/
private theorem mark_window (a p : Nat → Nat) (S j : Nat) (marks : List Nat)
    (hbot : p 0=j) (htop : p S=0)
    (moves : ∀ t<S, p t=p (t+1) ∨ p t=p (t+1)+1)
    (clean : ∀ t<S, t∉marks → p t=p (t+1)+1 ∧ bitRow a t (p (t+1))=0)
    (hj : j≤S) (t : Nat) (ht : t<j) (odd : diagBit a (j-1) t=1) :
    ∃ u ∈ marks, t≤u ∧ u≤t+(S-j) := by
  let L := S-j+1
  let k := t+L
  have fit : k≤S := by dsimp [k,L]; omega
  have bottom := path_delta p S moves 0 k (by simpa using fit)
  have top := path_delta p S moves k (S-k) (by omega)
  rw [Nat.zero_add,hbot] at bottom
  rw [Nat.add_sub_cancel' fit,htop] at top
  have low : p k ≤ j-1-t := by dsimp [k,L] at *; omega
  have high : j-1-t < p k+L := by dsimp [k,L] at *; omega
  apply Classical.byContradiction
  intro missing
  have all (u : Nat) (hu : u<L) :
      p (t+u)=p (t+u+1)+1 ∧ bitRow a (t+u) (p (t+u+1))=0 := by
    apply clean (t+u) (by dsimp [k] at fit; omega)
    intro mem
    exact missing ⟨t+u,mem,by omega,by dsimp [L] at hu; omega⟩
  have zero : edgeOnes (d a t) L (p k)=0 := right_even_edge a p t L all
  have cell := (MersenneBlocks.zero_edge_iff (d a t) L (p k)).mp zero
    (j-1-t-p k) (by omega)
  rw [show p k+(j-1-t-p k)=j-1-t by omega] at cell
  unfold diagBit at odd
  rw [bitRow_exact,cell] at odd
  omega

/-- A window list contains all possible targets of each mark; repetition in
the list is harmless because the target depths are distinct. -/
private def windows (marks : List Nat) (T : Nat) : List Nat :=
  marks.flatMap (fun u => (List.range (T+1)).map (fun k => u-k))

private theorem length_windows (marks : List Nat) (T : Nat) :
    (windows marks T).length = (T+1)*marks.length := by
  induction marks with
  | nil => simp [windows]
  | cons u marks ih =>
    change ((List.range (T+1)).map (fun k => u-k) ++ windows marks T).length = _
    rw [List.length_append,List.length_map,List.length_range,ih,List.length_cons,Nat.mul_succ]
    omega

private theorem covered_count (targets marks : List Nat) (T : Nat)
    (distinct : targets.Nodup)
    (cover : ∀ t∈targets, ∃ u∈marks, t≤u ∧ u≤t+T) :
    targets.length ≤ (T+1)*marks.length := by
  have sub : targets ⊆ windows marks T := by
    intro t ht
    obtain ⟨u,hu,lo,hi⟩ := cover t ht
    apply List.mem_flatMap.mpr
    refine ⟨u,hu,List.mem_map.mpr ⟨u-t, List.mem_range.mpr (by omega),by omega⟩⟩
  simpa [length_windows] using distinct.length_le_of_subset sub

/-- The preceding diagonal cannot carry more odd cells than a chosen path
can meet in its overlapping windows. No amplitude assumptions are needed
for this inequality; `c` is exactly the met parity toll. -/
theorem odd_diagonal_of_path {a : Nat → Nat} {S j c : Nat}
    (path : TollPath a S 0 j c) (hj : 1≤j) :
    edgeOnes a j 0 ≤ (S-j+1)*(S-j+c) := by
  have fit := (path_endpoint path).2
  obtain ⟨p,marks,hbot,htop,moves,clean,count⟩ := path_marks path
  let targets := oddDepths a (j-1)
  have distinct : targets.Nodup := List.filter_sublist.nodup List.nodup_range
  have card := covered_count targets marks (S-j) distinct (by
    intro t ht
    have inside := List.mem_filter.mp ht
    have depth := List.mem_range.mp inside.1
    have odd := beq_iff_eq.mp inside.2
    exact mark_window a p S j marks hbot htop moves clean (by omega) t (by omega) odd)
  have len : targets.length = edgeOnes a j 0 := by
    dsimp [targets]
    rw [length_oddDepths,show j-1+1=j by omega]
  rw [len] at card
  exact Nat.le_trans card (Nat.mul_le_mul_left _ (by omega))

/-- For every larger-parent path its toll is at most the actual amplitude
loss. This is the all-source diagonal restriction. -/
theorem source_diagonal_bound {a : Nat → Nat} {S j c : Nat}
    (path : TollPath a S 0 j c) (hj : 1≤j)
    (budget : d a S 0+c≤a j) :
    edgeOnes a j 0 ≤ (S-j+1)*(S-j+(a j-d a S 0)) := by
  exact Nat.le_trans (odd_diagonal_of_path path hj) (Nat.mul_le_mul_left _ (by omega))

/-- The greedy choice of a larger parent has a parity toll bounded by the
exact amplitude loss from that same source. -/
theorem greedy_toll (a : Nat → Nat) (S i : Nat) :
    ∃ c, TollPath a S i (GreedyFootprint.leaf a S i) c ∧
      d a S i+c≤a (GreedyFootprint.leaf a S i) := by
  induction S generalizing i with
  | zero => exact ⟨0,.leaf i,by simp [d,GreedyFootprint.leaf]⟩
  | succ s ih =>
    rw [GreedyFootprint.leaf]
    by_cases le : d a s (i+1)≤d a s i
    · rw [ite_eq_left le]
      obtain ⟨c,path,budget⟩ := ih i
      refine ⟨_,.left path,?_⟩
      simp only [d,absDiff,bitRow_exact]
      omega
    · rw [ite_eq_right le]
      obtain ⟨c,path,budget⟩ := ih (i+1)
      refine ⟨_,.right path,?_⟩
      simp only [d,absDiff,bitRow_exact]
      omega

theorem greedy_source_diagonal_bound (a : Nat → Nat) (S j : Nat)
    (source : GreedyFootprint.leaf a S 0=j) (hj : 1≤j) :
    edgeOnes a j 0≤(S-j+1)*(S-j+(a j-d a S 0)) := by
  obtain ⟨c,path,budget⟩ := greedy_toll a S 0
  rw [source] at path budget
  exact source_diagonal_bound path hj budget

/-! With a larger-parent path, actual units need no charge for turns. -/

private def greedyPos (a : Nat → Nat) (S t : Nat) : Nat :=
  GreedyFootprint.leaf (d a t) (S-t) 0

private theorem greedy_segment (a : Nat → Nat) (S t L : Nat) (fit : t+L≤S) :
    greedyPos a S t = GreedyFootprint.leaf (d a t) L (greedyPos a S (t+L)) := by
  unfold greedyPos
  rw [show S-t=L+(S-(t+L)) by omega,GreedyFootprint.leaf_restart]
  rw [show d (d a t) L = d a (t+L) from funext (fun i => (d_restart a t L i).symm)]

private theorem greedy_step (a : Nat → Nat) (S t : Nat) (ht : t<S) :
    greedyPos a S t =
      if d a t (greedyPos a S (t+1)+1) ≤ d a t (greedyPos a S (t+1)) then
        greedyPos a S (t+1) else greedyPos a S (t+1)+1 := by
  exact greedy_segment a S t 1 (by omega)

private theorem greedy_value_noninc (a : Nat → Nat) (S t : Nat) (ht : t<S) :
    d a (t+1) (greedyPos a S (t+1)) ≤ d a t (greedyPos a S t) := by
  rw [greedy_step a S t ht]
  simp only [d,absDiff]
  split <;> omega

private theorem noninc_segment (v : Nat → Nat) (S : Nat)
    (mono : ∀ t<S, v (t+1)≤v t) (t L : Nat) (ht : t+L≤S) :
    v (t+L)≤v t := by
  induction L with
  | zero => simp
  | succ L ih =>
    have x := mono (t+L) (by omega)
    rw [show t+(L+1)=t+L+1 by omega]
    exact Nat.le_trans x (ih (by omega))

private def lossMarks (v : Nat → Nat) (S : Nat) : List Nat :=
  (List.range S).filter (fun t => decide (v (t+1)<v t))

private theorem loss_count (v : Nat → Nat) (S : Nat)
    (mono : ∀ t<S, v (t+1)≤v t) :
    (lossMarks v S).length≤v 0-v S := by
  induction S with
  | zero => simp [lossMarks]
  | succ S ih =>
    have old := ih (fun t ht => mono t (by omega))
    have next := mono S (by omega)
    have bound := noninc_segment v (S+1) mono 0 S (by omega)
    simp only [Nat.zero_add] at bound
    unfold lossMarks at ⊢
    rw [List.range_succ,List.filter_append,List.length_append]
    change (lossMarks v S).length+((([S] : List Nat)).filter (fun t => decide (v (t+1)<v t))).length≤_
    by_cases loss : v (S+1)<v S
    · simp [loss]
      omega
    · simp [loss]
      omega

private theorem flat_segment (v : Nat → Nat) (S t L : Nat)
    (mono : ∀ r<S, v (r+1)≤v r) (fit : t+L≤S)
    (none : ∀ k<L, t+k∉lossMarks v S) : v t=v (t+L) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have old := ih (by omega) (fun k hk => none k (by omega))
    have hmem := none L (by omega)
    have hdec := mono (t+L) (by omega)
    have loss : ¬ v (t+L+1)<v (t+L) := by
      intro yes
      apply hmem
      simp [lossMarks,yes]
      omega
    rw [show t+(L+1)=t+L+1 by omega]
    omega

/-- Actual unit cells on a right diagonal; as with `oddDepths`, their depths
are enumerated without repetition. -/
def unitDepths (a : Nat → Nat) (n : Nat) : List Nat :=
  (List.range (n+1)).filter (fun t => d a t (n-t)==1)

/-- If the chosen greedy source supports a root of at least two, every
preceding unit is within a window of a strictly positive amplitude loss.
The resulting count has no charge for left moves. -/
theorem unit_diagonal_bound (a : Nat → Nat) (S j : Nat)
    (source : GreedyFootprint.leaf a S 0=j) (hj : 1≤j)
    (bad : 2≤d a S 0) :
    (unitDepths a (j-1)).length ≤ (S-j+1)*(a j-d a S 0) := by
  let p := greedyPos a S
  let v := fun t => d a t (p t)
  have hbot : p 0=j := by simpa [p,greedyPos,d] using source
  have htop : p S=0 := by simp [p,greedyPos,GreedyFootprint.leaf]
  have moves (t : Nat) (ht : t<S) : p t=p (t+1) ∨ p t=p (t+1)+1 := by
    change greedyPos a S t=greedyPos a S (t+1) ∨ greedyPos a S t=greedyPos a S (t+1)+1
    rw [greedy_step a S t ht]
    split <;> simp
  have fit := path_delta p S moves 0 S (by omega)
  rw [Nat.zero_add,hbot,htop] at fit
  have js : j≤S := by omega
  have mono (t : Nat) (ht : t<S) : v (t+1)≤v t := greedy_value_noninc a S t ht
  have start : v 0=a j := by simp [v,d,hbot]
  have finish : v S=d a S 0 := by simp [v,htop]
  let marks := lossMarks v S
  let targets := unitDepths a (j-1)
  have distinct : targets.Nodup := List.filter_sublist.nodup List.nodup_range
  have card := covered_count targets marks (S-j) distinct (by
    intro t ht
    have inside := List.mem_filter.mp ht
    have depth := List.mem_range.mp inside.1
    have unit := beq_iff_eq.mp inside.2
    let L := S-j+1
    let k := t+L
    have fit : k≤S := by dsimp [k,L]; omega
    have bot := path_delta p S moves 0 k (by simpa using fit)
    have top := path_delta p S moves k (S-k) (by omega)
    rw [Nat.zero_add,hbot] at bot
    rw [Nat.add_sub_cancel' fit,htop] at top
    have low : p k≤j-1-t := by dsimp [k,L] at *; omega
    have high : j-1-t≤p k+L := by dsimp [k,L] at *; omega
    apply Classical.byContradiction
    intro missing
    have none (u : Nat) (hu : u<L) : t+u∉lossMarks v S := by
      intro mem
      exact missing ⟨t+u,mem,by omega,by dsimp [L] at hu; omega⟩
    have flat : v t=v k := flat_segment v S t L mono fit none
    have valge := noninc_segment v S mono k (S-k) (by omega)
    rw [Nat.add_sub_cancel' fit,finish] at valge
    have chosen : p t=GreedyFootprint.leaf (d a t) L (p k) :=
      greedy_segment a S t L fit
    have tip : d (d a t) L (p k)=v k := by rw [←d_restart]
    have equal : d a t (GreedyFootprint.leaf (d a t) L (p k))=d (d a t) L (p k) := by
      rw [←chosen,tip]; exact flat
    have div := GreedyFootprint.lossless_divides (d a t) L (p k) equal (j-1-t) low high
    rw [tip,unit] at div
    have small := Nat.le_of_dvd (by decide : 0<1) div
    omega)
  have loss := loss_count v S mono
  rw [start,finish] at loss
  exact Nat.le_trans card (Nat.mul_le_mul_left _ loss)

private theorem nodup_ofFn_inj {K : Nat} {f : Fin K → Nat}
    (inj : Function.Injective f) : (List.ofFn f).Nodup := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [List.ofFn_succ,List.nodup_cons]
    constructor
    · intro mem
      obtain ⟨i,eq⟩ := List.mem_ofFn.mp mem
      exact Fin.succ_ne_zero i (inj eq)
    · apply ih
      intro i j eq
      have same := congrArg Fin.val (inj eq)
      apply Fin.ext
      simp at same
      omega

/-- The all-source budget diverges along sources escaping every finite
prefix, conditional only on the two-color runs hypothesis of Shiu. -/
theorem prime_source_budget_diverges (runs : DiagonalDivergence.TwoColorRuns) (K : Nat) :
    ∃ J, ∀ S j c, J≤j → TollPath h1 S 0 j c → h S 0+c≤h1 j →
      K≤(S-j+1)*(S-j+(h1 j-h S 0)) := by
  obtain ⟨N,all⟩ := DiagonalDivergence.prime_diagonal_divergence runs 0 K
  refine ⟨N+1,fun S j c hj path budget => ?_⟩
  obtain ⟨f,inj,good⟩ := all (j-1) (by omega)
  have sub : List.ofFn f ⊆ oddDepths h1 (j-1) := by
    intro t ht
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp ht
    obtain ⟨_,le,one⟩ := good k
    simp only [oddDepths,List.mem_filter,List.mem_range,beq_iff_eq,diagBit,bitRow_exact]
    exact ⟨by omega,one⟩
  have card := (nodup_ofFn_inj inj).length_le_of_subset sub
  rw [List.length_ofFn,length_oddDepths,show j-1+1=j by omega] at card
  exact Nat.le_trans card (source_diagonal_bound path (by omega) budget)

theorem prime_source_budget_eight (S j c : Nat) (hj : 61≤j)
    (path : TollPath h1 S 0 j c) (budget : h S 0+c≤h1 j) :
    8≤(S-j+1)*(S-j+(h1 j-h S 0)) := by
  have count := prime_diagonal_eight (j-1) (by omega)
  rw [show j-1+1=j by omega] at count
  exact Nat.le_trans count (source_diagonal_bound path (by omega) budget)

theorem prime_greedy_budget_diverges (runs : DiagonalDivergence.TwoColorRuns) (K : Nat) :
    ∃ J, ∀ S j, J≤j → GreedyFootprint.leaf h1 S 0=j →
      K≤(S-j+1)*(S-j+(h1 j-h S 0)) := by
  obtain ⟨J,all⟩ := prime_source_budget_diverges runs K
  refine ⟨J,fun S j hj source => ?_⟩
  obtain ⟨c,path,budget⟩ := greedy_toll h1 S 0
  rw [source] at path budget
  exact all S j c hj path budget

/-- Shiu's two-color runs also make the greedy source escape every fixed
prefix, converting the source-index bound to an all-late-depth bound. -/
theorem prime_greedy_budget_eventually_diverges (runs : DiagonalDivergence.TwoColorRuns) (K : Nat) :
    ∃ R, ∀ S, R≤S →
      let j := GreedyFootprint.leaf h1 S 0
      K≤(S-j+1)*(S-j+(h1 j-h S 0)) := by
  obtain ⟨J,all⟩ := prime_greedy_budget_diverges runs K
  obtain ⟨R,escape⟩ := SourceEscape.prime_source_escape_of_runs runs J
  exact ⟨R,fun S hs => all S _ (by have := escape S hs; omega) rfl⟩

/-- A bounded number of left moves and bounded amplitude loss are mutually
impossible on all sufficiently late greedy paths. -/
theorem prime_greedy_bounded_budget_excluded (runs : DiagonalDivergence.TwoColorRuns) (A B : Nat) :
    ∃ R, ∀ S, R≤S →
      let j := GreedyFootprint.leaf h1 S 0
      A<S-j ∨ B<h1 j-h S 0 := by
  obtain ⟨R,all⟩ := prime_greedy_budget_eventually_diverges runs ((A+1)*(A+B)+1)
  refine ⟨R,fun S hs => ?_⟩
  let j := GreedyFootprint.leaf h1 S 0
  have big := all S hs
  change (A+1)*(A+B)+1≤(S-j+1)*(S-j+(h1 j-h S 0)) at big
  change A<S-j ∨ B<h1 j-h S 0
  by_cases lt : A<S-j
  · exact Or.inl lt
  · right
    apply Nat.lt_of_not_ge
    intro loss
    have small := Nat.mul_le_mul (show S-j+1≤A+1 by omega)
      (show S-j+(h1 j-h S 0)≤A+B by omega)
    omega

end Conjecture.SourceDiagonal
