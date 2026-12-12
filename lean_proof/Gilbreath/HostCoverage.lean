import Gilbreath.Problem
import Gilbreath.Trace

namespace Gilbreath.HostCoverage

abbrev S : Nat := Gilbreath.Trace.segInts

structure Task where
  sid : Nat
  coreL : Nat
  coreSegs : Nat
  haloSegs : Nat
  deriving DecidableEq, Repr

def span (nseg : Nat) : Nat := (nseg-1)*S

def rawH (t : Task) : Nat := t.coreL+t.coreSegs*S

def coreH (X : Nat) (t : Task) : Nat := min X (rawH t)
def haloH (X : Nat) (t : Task) : Nat := min X (t.coreL+(t.coreSegs+t.haloSegs)*S)

/-- Exact branch structure in main.cu1113-1117; clipping is separate. -/
def makeTask (X nseg sid L : Nat) : Task :=
  let rem := X-L
  let c := if rem≥span nseg then nseg-1 else (rem+S-1)/S
  ⟨sid,L,c,if L+c*S<X then 1 else 0⟩

theorem ceil_bounds (r s n : Nat) (hs : 0<s) (hr : 0<r) (hb : r≤n*s) :
    0<(r+s-1)/s ∧ r≤((r+s-1)/s)*s ∧ (r+s-1)/s≤n := by
  have hp := Nat.div_pos (a:=r+s-1) (b:=s) (by omega) hs
  have hm := Nat.mod_lt (r+s-1) hs
  have he := Nat.mod_add_div (r+s-1) s
  have hc : r≤((r+s-1)/s)*s := by
    rw [Nat.mul_comm s] at he
    omega
  have hu : (r+s-1)/s≤n := (Nat.div_le_iff_le_mul hs).mpr (by omega)
  exact ⟨hp,hc,hu⟩

theorem task_progress (X nseg sid L : Nat) (hn : 2≤nseg) (hL : L<X) :
    L<rawH (makeTask X nseg sid L) := by
  have hs : 0<S := by change 0<1966080; omega
  change L < L+(if X-L≥span nseg then nseg-1 else (X-L+S-1)/S)*S
  split
  · have hp := Nat.mul_pos (show 0<nseg-1 by omega) hs
    omega
  · have hp := Nat.div_pos (a:=X-L+S-1) (b:=S) (by omega) hs
    have hq := Nat.mul_pos hp hs
    omega

theorem task_core_endpoint (X nseg sid L : Nat) (_hn : 2≤nseg) (hL : L<X) :
    coreH X (makeTask X nseg sid L)=min X (L+span nseg) := by
  change min X (L+(if X-L≥span nseg then nseg-1 else (X-L+S-1)/S)*S) = min X (L+span nseg)
  split
  · rfl
  · rename_i hb
    have hc := (ceil_bounds (X-L) S (nseg-1) (by change 0<1966080; omega) (by omega)
      (by unfold span at hb; omega)).2.1
    have hspan : X≤L+span nseg := by omega
    rw [Nat.min_eq_left (by omega), Nat.min_eq_left hspan]

theorem task_shape (X nseg sid L : Nat) (hn : 2≤nseg) (hL : L<X) :
    1≤(makeTask X nseg sid L).coreSegs ∧
    (makeTask X nseg sid L).coreSegs≤nseg-1 ∧
    (makeTask X nseg sid L).haloSegs≤1 := by
  let c := if X-L≥span nseg then nseg-1 else (X-L+S-1)/S
  change 1≤c ∧ c≤nseg-1 ∧ (if L+c*S<X then 1 else 0)≤1
  have hc : 1≤c ∧ c≤nseg-1 := by
    dsimp only [c]
    split
    · omega
    · rename_i hb
      have hh := ceil_bounds (X-L) S (nseg-1) (by change 0<1966080; omega) (by omega)
        (by unfold span at hb; omega)
      exact ⟨hh.1,hh.2.2⟩
  refine ⟨hc.1,hc.2,?_⟩
  split <;> omega

theorem task_halo_endpoint (X nseg sid L : Nat) :
    haloH X (makeTask X nseg sid L)=min X (coreH X (makeTask X nseg sid L)+S) := by
  have hg (c : Nat) : min X (L+(c+(if L+c*S<X then 1 else 0))*S) =
      min X (min X (L+c*S)+S) := by
    split <;> simp only [Nat.add_mul, Nat.one_mul, Nat.add_zero] <;> omega
  exact hg (if X-L≥span nseg then nseg-1 else (X-L+S-1)/S)

/-- The source advances the un-clipped endpoint, including its final overshoot.
    Invalid configurations stop; on nseg≥2 this added branch is never selected. -/
def tasks (X nseg sid L : Nat) : List Task :=
  if h : L<X ∧ 2≤nseg then
    let t := makeTask X nseg sid L
    t :: tasks X nseg (sid+1) (rawH t)
  else []
termination_by X-L
decreasing_by
  have hp := task_progress X nseg sid L h.2 h.1
  omega

theorem tasks_done (X nseg sid L : Nat) (h : X≤L) : tasks X nseg sid L=[] := by
  rw [tasks]
  simp [show ¬L<X by omega]

theorem tasks_step (X nseg sid L : Nat) (hn : 2≤nseg) (hL : L<X) :
    tasks X nseg sid L=makeTask X nseg sid L ::
      tasks X nseg (sid+1) (rawH (makeTask X nseg sid L)) := by
  rw [tasks]
  simp [hn,hL]

/-- Exact finite interval, independent of all GPU sieve computations. -/
def primeInterval (L H : Nat) : List Nat :=
  (List.range' L (H-L)).filter (fun p => decide (Gilbreath.Problem.Prime p))

theorem primeInterval_empty (L H : Nat) (h : H≤L) : primeInterval L H=[] := by
  simp [primeInterval, show H-L=0 by omega]

theorem primeInterval_split (L M H : Nat) (hLM : L≤M) (hMH : M≤H) :
    primeInterval L M ++ primeInterval M H=primeInterval L H := by
  unfold primeInterval
  rw [← List.filter_append]
  have ht := List.range'_append_1 (s:=L) (m:=M-L) (n:=H-M)
  rw [show L+(M-L)=M by omega, show (M-L)+(H-M)=H-L by omega] at ht
  rw [ht]

theorem primeInterval_zero (X : Nat) :
    primeInterval 0 X=Gilbreath.Problem.primesBelow X := by
  simp [primeInterval, Gilbreath.Problem.primesBelow, List.range_eq_range']

def corePrimes (X : Nat) (t : Task) : List Nat := primeInterval t.coreL (coreH X t)
def windowPrimes (X : Nat) (t : Task) : List Nat := primeInterval t.coreL (haloH X t)
def haloPrimes (X : Nat) (t : Task) : List Nat := primeInterval (coreH X t) (haloH X t)

def collectCores (X : Nat) : List Task → List Nat
  | [] => []
  | t::ts => corePrimes X t ++ collectCores X ts

/-- Coverage is derived from the terminating source task loop, not postulated. -/
theorem task_cores_exact (X nseg sid L : Nat) (hn : 2≤nseg) :
    collectCores X (tasks X nseg sid L)=primeInterval L X := by
  induction hd : X-L using Nat.strongRecOn generalizing sid L with
  | ind d ih =>
    by_cases hL : L<X
    · rw [tasks_step X nseg sid L hn hL, collectCores]
      have hp := task_progress X nseg sid L hn hL
      have hrec := ih (X-rawH (makeTask X nseg sid L)) (by omega)
        (sid+1) (rawH (makeTask X nseg sid L)) rfl
      rw [hrec]
      by_cases hr : rawH (makeTask X nseg sid L)≤X
      · unfold corePrimes coreH
        rw [Nat.min_eq_right hr]
        exact primeInterval_split L _ X (by omega) hr
      · rw [primeInterval_empty _ X (by omega), List.append_nil]
        unfold corePrimes coreH
        rw [Nat.min_eq_left (by omega)]
        rfl
    · rw [tasks_done X nseg sid L (by omega), collectCores, primeInterval_empty L X (by omega)]

theorem primeInterval_mem (L H p : Nat) :
    p∈primeInterval L H ↔ L≤p ∧ p<H ∧ Gilbreath.Problem.Prime p := by
  simp only [primeInterval, List.mem_filter, decide_eq_true_eq, List.mem_range']
  constructor
  · rintro ⟨⟨i,hi,he⟩,hp⟩
    simp only [Nat.one_mul] at he
    exact ⟨by omega,by omega,hp⟩
  · rintro ⟨hL,hH,hp⟩
    exact ⟨⟨p-L,by omega,by omega⟩,hp⟩

theorem cpu_and_task_cores (X nseg : Nat) (hn : 2≤nseg) (hX : S≤X) :
    primeInterval 2 S ++ collectCores X (tasks X nseg 0 S)=Gilbreath.Problem.primesBelow X := by
  rw [task_cores_exact X nseg 0 S hn]
  have hsmall : primeInterval 0 2=[] := by decide
  have hcpu := primeInterval_split 0 2 S (by omega) (by change 2≤1966080; omega)
  rw [hsmall, List.nil_append] at hcpu
  rw [hcpu, primeInterval_split 0 S X (by omega) hX, primeInterval_zero]

def sumCoreCounts (X : Nat) : List Task → Nat
  | [] => 0
  | t::ts => (corePrimes X t).length+sumCoreCounts X ts

theorem sumCoreCounts_exact (X : Nat) (ts : List Task) :
    sumCoreCounts X ts=(collectCores X ts).length := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [sumCoreCounts, collectCores, ih]

theorem source_prime_count_exact (X nseg : Nat) (hn : 2≤nseg) (hX : S≤X) :
    (primeInterval 2 S).length+sumCoreCounts X (tasks X nseg 0 S)=Gilbreath.Problem.primeCount X := by
  rw [sumCoreCounts_exact, ← List.length_append, cpu_and_task_cores X nseg hn hX]
  rfl

theorem task_head (X nseg sid L : Nat) (t : Task) (rest : List Task)
    (h : tasks X nseg sid L=t::rest) :
    t=makeTask X nseg sid L ∧ L<X ∧ 2≤nseg := by
  rw [tasks] at h
  split at h
  · rename_i hg
    exact ⟨(List.cons.inj h).1.symm,hg.1,hg.2⟩
  · contradiction

def adjacentCores (X : Nat) : List Task → Prop
  | [] => True
  | [_] => True
  | t::u::rest => coreH X t=u.coreL ∧ t.sid+1=u.sid ∧ adjacentCores X (u::rest)

theorem tasks_adjacent (X nseg sid L : Nat) (hn : 2≤nseg) :
    adjacentCores X (tasks X nseg sid L) := by
  induction hd : X-L using Nat.strongRecOn generalizing sid L with
  | ind d ih =>
    by_cases hL : L<X
    · rw [tasks_step X nseg sid L hn hL]
      have hp := task_progress X nseg sid L hn hL
      have hrec := ih (X-rawH (makeTask X nseg sid L)) (by omega)
        (sid+1) (rawH (makeTask X nseg sid L)) rfl
      cases he : tasks X nseg (sid+1) (rawH (makeTask X nseg sid L)) with
      | nil => trivial
      | cons u rest =>
        have hh := task_head X nseg (sid+1) (rawH (makeTask X nseg sid L)) u rest he
        rw [he] at hrec
        change _ ∧ _ ∧ adjacentCores X (u::rest)
        refine ⟨?_,?_,hrec⟩
        · rw [hh.1]
          change min X (rawH (makeTask X nseg sid L))=rawH (makeTask X nseg sid L)
          exact Nat.min_eq_right (by omega)
        · rw [hh.1]
          rfl
    · rw [tasks_done X nseg sid L (by omega)]
      trivial

/-- The preceding halo equals the successor's first interval even when clipped atX. -/
theorem overlap_exact (X nseg sid L : Nat) (u : Task)
    (hnext : coreH X (makeTask X nseg sid L)=u.coreL) :
    haloPrimes X (makeTask X nseg sid L)=primeInterval u.coreL (min X (u.coreL+S)) := by
  unfold haloPrimes
  rw [task_halo_endpoint, hnext]

/-- Every integer in the requested remaining range lies in a generated core. -/
theorem task_integer_coverage (X nseg sid L i : Nat) (hn : 2≤nseg) (hi : L≤i ∧ i<X) :
    ∃ t∈tasks X nseg sid L, t.coreL≤i ∧ i<coreH X t := by
  induction hd : X-L using Nat.strongRecOn generalizing sid L with
  | ind d ih =>
    have hL : L<X := by omega
    have hp := task_progress X nseg sid L hn hL
    rw [tasks_step X nseg sid L hn hL]
    by_cases hc : i<coreH X (makeTask X nseg sid L)
    · exact ⟨makeTask X nseg sid L,by simp,hi.1,hc⟩
    · have hr : rawH (makeTask X nseg sid L)≤i := by
        unfold coreH at hc
        omega
      obtain ⟨t,ht,hcov⟩ := ih (X-rawH (makeTask X nseg sid L)) (by omega)
        (sid+1) (rawH (makeTask X nseg sid L)) ⟨hr,hi.2⟩ rfl
      exact ⟨t,by simp [ht],hcov⟩

theorem endpoints_order (X : Nat) (t : Task) : coreH X t≤haloH X t := by
  unfold coreH haloH rawH
  rw [Nat.add_mul]
  omega

theorem window_decomposition (X : Nat) (t : Task) (hL : t.coreL≤coreH X t) :
    corePrimes X t ++ haloPrimes X t=windowPrimes X t :=
  primeInterval_split _ _ _ hL (endpoints_order X t)

theorem primeInterval_global_decomposition (L H X : Nat) (hLH : L≤H) (hHX : H≤X) :
    primeInterval 0 L ++ (primeInterval L H ++ primeInterval H X)=Gilbreath.Problem.primesBelow X := by
  rw [primeInterval_split L H X hLH hHX, primeInterval_split 0 L X (by omega) (by omega), primeInterval_zero]

theorem interval_global_index (L H X j : Nat) (hLH : L≤H) (hHX : H≤X)
    (hj : j<(primeInterval L H).length) :
    (Gilbreath.Problem.primesBelow X)[Gilbreath.Problem.primeCount L+j]! = (primeInterval L H)[j]! := by
  have he := primeInterval_global_decomposition L H X hLH hHX
  have hl : Gilbreath.Problem.primeCount L=(primeInterval 0 L).length := by
    rw [primeInterval_zero]; rfl
  rw [hl, ← he]
  simp only [List.getElem!_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hj]

/-- GPU first gap starts at global odd-prime half-gap index pi(L)-1. -/
theorem interval_global_halfGap (L H X j : Nat) (hLH : L≤H) (hHX : H≤X)
    (hcount : 1≤Gilbreath.Problem.primeCount L) (hj : j+1<(primeInterval L H).length) :
    ((primeInterval L H)[j+1]!-(primeInterval L H)[j]!)/2 =
      Gilbreath.halfGap (fun i => (Gilbreath.Problem.primesBelow X)[i]!)
        (Gilbreath.Problem.primeCount L-1+j) := by
  simp only [Gilbreath.halfGap]
  rw [show Gilbreath.Problem.primeCount L-1+j+2=Gilbreath.Problem.primeCount L+(j+1) by omega,
    show Gilbreath.Problem.primeCount L-1+j+1=Gilbreath.Problem.primeCount L+j by omega,
    interval_global_index L H X (j+1) hLH hHX hj,
    interval_global_index L H X j hLH hHX (by omega)]

theorem interval_count (L H : Nat) (hLH : L≤H) :
    Gilbreath.Problem.primeCount L+(primeInterval L H).length=Gilbreath.Problem.primeCount H := by
  have he := congrArg List.length (primeInterval_split 0 L H (by omega) hLH)
  simpa only [List.length_append, primeInterval_zero, Gilbreath.Problem.primeCount] using he

/-- Exact gluing offset increment across a nonempty counted prime prefix. -/
theorem halfGap_offset_increment (L H : Nat) (hLH : L≤H)
    (hcount : 1≤Gilbreath.Problem.primeCount L) :
    Gilbreath.Problem.primeCount L-1+(primeInterval L H).length=
      Gilbreath.Problem.primeCount H-1 := by
  have hh := interval_count L H hLH
  omega

/-- The global seam's count condition supplies the exact half-gap dependency extent. -/
theorem halo_dependency_extent (X : Nat) (t : Task) (K : Nat)
    (hL : t.coreL≤coreH X t) (hK : 1≤K) (hh : K≤(haloPrimes X t).length) :
    (corePrimes X t).length+(K-1)≤(windowPrimes X t).length-1 := by
  have he := congrArg List.length (window_decomposition X t hL)
  simp only [List.length_append] at he
  omega

/-- CPU initialization omits the prime2, so its core has one fewer half-gap start. -/
theorem cpu_halo_dependency_extent (core halo K : Nat) (hc : 1≤core)
    (hK : 1≤K) (hh : K≤halo) : core-1+(K-1)≤core+halo-2 := by omega

/-- Local window agreement follows from exact interval enumeration on every
    available pair, with the source's global index offset; no buffer equality premise. -/
theorem window_pair_agreement (X : Nat) (t : Task) (j : Nat)
    (hL : t.coreL≤coreH X t) (hcount : 1≤Gilbreath.Problem.primeCount t.coreL)
    (hj : j+1<(windowPrimes X t).length) :
    ((windowPrimes X t)[j+1]!-(windowPrimes X t)[j]!)/2 =
      Gilbreath.halfGap (fun i => (Gilbreath.Problem.primesBelow X)[i]!)
        (Gilbreath.Problem.primeCount t.coreL-1+j) := by
  apply interval_global_halfGap t.coreL (haloH X t) X j
  · exact Nat.le_trans hL (endpoints_order X t)
  · exact Nat.min_le_left _ _
  · exact hcount
  · exact hj

theorem primeCount_mono (L H : Nat) (h : L≤H) :
    Gilbreath.Problem.primeCount L≤Gilbreath.Problem.primeCount H := by
  have hh := interval_count L H h
  omega

/-- Prime-index core coverage, derived from the same generated task recursion. -/
theorem task_index_coverage (X nseg sid L idx : Nat) (hn : 2≤nseg) (hLX : L≤X)
    (hi : Gilbreath.Problem.primeCount L≤idx ∧ idx<Gilbreath.Problem.primeCount X) :
    ∃ t∈tasks X nseg sid L, t.coreL≤coreH X t ∧
      Gilbreath.Problem.primeCount t.coreL≤idx ∧ idx<Gilbreath.Problem.primeCount (coreH X t) := by
  induction hd : X-L using Nat.strongRecOn generalizing sid L with
  | ind d ih =>
    have hL : L<X := by
      by_cases h : L=X
      · subst L; omega
      · omega
    have hp := task_progress X nseg sid L hn hL
    rw [tasks_step X nseg sid L hn hL]
    by_cases hc : idx<Gilbreath.Problem.primeCount (coreH X (makeTask X nseg sid L))
    · refine ⟨makeTask X nseg sid L,by simp,?_,hi.1,hc⟩
      change L≤min X (rawH (makeTask X nseg sid L))
      omega
    · have hr : rawH (makeTask X nseg sid L)<X := by
        by_cases he : X≤rawH (makeTask X nseg sid L)
        · have hh : coreH X (makeTask X nseg sid L)=X := Nat.min_eq_left he
          rw [hh] at hc
          omega
        · omega
      have hcore : coreH X (makeTask X nseg sid L)=rawH (makeTask X nseg sid L) :=
        Nat.min_eq_right (by omega)
      rw [hcore] at hc
      obtain ⟨t,ht,hcov⟩ := ih (X-rawH (makeTask X nseg sid L)) (by omega)
        (sid+1) (rawH (makeTask X nseg sid L)) (by omega) ⟨by omega,hi.2⟩ rfl
      exact ⟨t,by simp [ht],hcov⟩

theorem tasks_member_start (X nseg sid L : Nat) (t : Task)
    (hm : t∈tasks X nseg sid L) : L≤t.coreL := by
  induction hd : X-L using Nat.strongRecOn generalizing sid L with
  | ind d ih =>
    rw [tasks] at hm
    split at hm
    · rename_i hg
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact Nat.le_refl L
      · have hprog := task_progress X nseg sid L hg.2 hg.1
        have hh := ih (X-rawH (makeTask X nseg sid L)) (by omega)
          (sid+1) (rawH (makeTask X nseg sid L)) hm rfl
        exact Nat.le_trans (Nat.le_of_lt hprog) hh
    · contradiction

def coreIndexLength (X : Nat) (t : Task) : Nat :=
  if coreH X t<X then (corePrimes X t).length else (corePrimes X t).length-1

/-- Full global half-gap start coverage needed by gluing. The CPU prefix owns
    pi(S)-1 starts; a final task owns one fewer start because there is no next prime. -/
theorem global_halfGap_coverage (X nseg i : Nat) (hn : 2≤nseg) (hX : S≤X)
    (hi : i+2<Gilbreath.Problem.primeCount X) :
    i<Gilbreath.Problem.primeCount S-1 ∨
    ∃ t∈tasks X nseg 0 S, Gilbreath.Problem.primeCount t.coreL-1≤i ∧
      i<Gilbreath.Problem.primeCount t.coreL-1+coreIndexLength X t := by
  by_cases hc : i+1<Gilbreath.Problem.primeCount S
  · left; omega
  · right
    obtain ⟨t,ht,hL,hlo,hhi⟩ := task_index_coverage X nseg 0 S (i+1) hn hX ⟨by omega,by omega⟩
    have hcnt := interval_count t.coreL (coreH X t) hL
    have hp : Gilbreath.Problem.primeCount t.coreL≥1 := by
      have hs : 2≤Gilbreath.Problem.primeCount S :=
        Gilbreath.Problem.primesBelow_length_ge_two (by change 4≤1966080; omega)
      have hh := primeCount_mono S t.coreL (tasks_member_start X nseg 0 S t ht)
      omega
    refine ⟨t,ht,by omega,?_⟩
    unfold coreIndexLength corePrimes
    split
    · omega
    · rename_i hf
      have he : coreH X t≤X := Nat.min_le_left _ _
      have hx : coreH X t=X := by omega
      rw [hx] at hcnt ⊢
      omega

theorem source_halo_flag (X nseg sid L : Nat) :
    (makeTask X nseg sid L).haloSegs =
      if coreH X (makeTask X nseg sid L)<X then 1 else 0 := by
  have hg (r : Nat) : (if r<X then 1 else 0)=(if min X r<X then 1 else 0) := by
    split <;> split <;> omega
  exact hg (rawH (makeTask X nseg sid L))

/-- Literal main.cu494-496 count equals the gluing ownership length when
    every real halo is nonempty (the checked K≥1 halo bound implies this). -/
theorem source_core_gap_count (X nseg sid L : Nat)
    (hh : coreH X (makeTask X nseg sid L)<X →
      0<(haloPrimes X (makeTask X nseg sid L)).length) :
    (if 0<(makeTask X nseg sid L).haloSegs ∧
        0<(haloPrimes X (makeTask X nseg sid L)).length
      then (corePrimes X (makeTask X nseg sid L)).length
      else (corePrimes X (makeTask X nseg sid L)).length-1) =
      coreIndexLength X (makeTask X nseg sid L) := by
  rw [source_halo_flag]
  unfold coreIndexLength
  by_cases hf : coreH X (makeTask X nseg sid L)<X
  · simp [hf,hh hf]
  · simp [hf]

theorem task_total_segments_bound (X nseg sid L : Nat) (hn : 2≤nseg) (hL : L<X) :
    (makeTask X nseg sid L).coreSegs+(makeTask X nseg sid L).haloSegs≤nseg := by
  have hs := task_shape X nseg sid L hn hL
  omega

theorem final_overshoot_bound (X nseg sid L : Nat) (hL : L<X)
    (hf : X≤rawH (makeTask X nseg sid L)) :
    rawH (makeTask X nseg sid L)<X+S := by
  change X≤L+(if X-L≥span nseg then nseg-1 else (X-L+S-1)/S)*S at hf
  change L+(if X-L≥span nseg then nseg-1 else (X-L+S-1)/S)*S<X+S
  split
  · rename_i hb
    change (nseg-1)*S≤X-L at hb
    have hs : 0<S := by change 0<1966080; omega
    omega
  · have hq := Nat.div_mul_le_self (X-L+S-1) S
    omega

end Gilbreath.HostCoverage
