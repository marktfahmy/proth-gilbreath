import Gilbreath.HostHistory

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

namespace Gilbreath.HostCounter
open Gilbreath.HostHistory Gilbreath.HostCoverage Gilbreath.Trace

def exitBit (w : Worker) : Nat := if w=.exited then 1 else 0

def exitedCount (workers : Nat → Worker) : Nat → Nat
  | 0 => 0
  | n+1 => exitedCount workers n+exitBit (workers n)

theorem exitBit_le (w : Worker) : exitBit w≤1 := by unfold exitBit; split <;> omega

theorem exitedCount_le (workers : Nat → Worker) (n : Nat) : exitedCount workers n≤n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => have hb:=exitBit_le (workers n); simp only [exitedCount]; omega

theorem count_update_outside (workers : Nat → Worker) (actor n : Nat) (value : Worker)
    (ha : n≤actor) : exitedCount (updateWorker workers actor value) n=exitedCount workers n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [exitedCount,exitedCount,ih (by omega)]
    simp only [updateWorker,show n≠actor by omega,ite_false]

theorem count_update_inside (workers : Nat → Worker) (actor n : Nat) (value : Worker)
    (ha : actor<n) :
    exitedCount (updateWorker workers actor value) n+exitBit (workers actor)=
      exitedCount workers n+exitBit value := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : n=actor
    · subst actor
      rw [exitedCount,exitedCount,count_update_outside workers n n value (Nat.le_refl _)]
      simp only [updateWorker,ite_true]
      omega
    · have hi:=ih (by omega)
      rw [exitedCount,exitedCount]
      simp only [updateWorker,he,ite_false]
      omega

theorem tasks_length_bound (X nseg sid L : Nat) : (tasks X nseg sid L).length≤X-L := by
  by_cases h : L<X ∧ 2≤nseg
  · rw [tasks_step X nseg sid L h.2 h.1,List.length_cons]
    have hp:=task_progress X nseg sid L h.2 h.1
    have hi:=tasks_length_bound X nseg (sid+1) (rawH (makeTask X nseg sid L))
    omega
  · rw [tasks]
    simp [h]
termination_by X-L
decreasing_by
  have _hp:=task_progress X nseg sid L h.2 h.1
  omega

def SessionInvariant (s : Session) : Prop :=
  ConfigValid s.config ∧ s.X≤10^18 ∧ s.pending.length≤s.X ∧
    s.nextJob≤s.pending.length+exitedCount s.workers s.config.gpuCount

theorem start_invariant (journal : List Record) (X : Nat) (c : Config) (r : Initial)
    (hc : ConfigValid c) (hX : X≤10^18) :
    SessionInvariant (startSession journal X c r) := by
  unfold startSession assembleStart SessionInvariant
  refine ⟨hc,hX,?_,Nat.zero_le _⟩
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_trans (tasks_length_bound X c.nseg 0 S) (Nat.sub_le X S))

theorem claim_invariant (s : Session) (actor : Nat) (hs : SessionInvariant s) :
    SessionInvariant (claim s actor) := by
  have hb:=hs.2.2.2
  unfold claim
  split
  · rename_i hen
    rcases hen with ⟨ha,hw,hf⟩
    cases hg : s.pending[s.nextJob]? with
    | none =>
      have he:=count_update_inside s.workers actor s.config.gpuCount .exited ha
      have hz : exitBit (s.workers actor)=0 := by rw [hw]; simp [exitBit]
      have ho : exitBit Worker.exited=1 := by decide
      simp only [hz,ho,Nat.add_zero] at he
      refine ⟨hs.1,hs.2.1,hs.2.2.1,?_⟩
      change s.nextJob+1≤s.pending.length+exitedCount (updateWorker s.workers actor .exited) s.config.gpuCount
      omega
    | some task =>
      have hl : s.nextJob<s.pending.length := List.getElem?_eq_some_iff.mp hg |>.1
      have he:=count_update_inside s.workers actor s.config.gpuCount (.busy task) ha
      have hz : exitBit (s.workers actor)=0 := by rw [hw]; simp [exitBit]
      have ho : exitBit (Worker.busy task)=0 := by simp [exitBit]
      simp only [hz,ho,Nat.add_zero] at he
      refine ⟨hs.1,hs.2.1,hs.2.2.1,?_⟩
      change s.nextJob+1≤s.pending.length+exitedCount (updateWorker s.workers actor (.busy task)) s.config.gpuCount
      omega
  · exact hs

theorem commit_invariant (s : Session) (actor : Nat) (task : Task) (r : Record)
    (hs : SessionInvariant s) (ha : actor<s.config.gpuCount) (hw : s.workers actor=.busy task) :
    SessionInvariant (commit s actor r) := by
  have he:=count_update_inside s.workers actor s.config.gpuCount .idle ha
  have hz : exitBit (s.workers actor)=0 := by rw [hw]; simp [exitBit]
  have ho : exitBit Worker.idle=0 := by decide
  simp only [hz,ho,Nat.add_zero] at he
  unfold commit applyAdvanced SessionInvariant
  exact ⟨hs.1,hs.2.1,hs.2.2.1,by simpa only [he] using hs.2.2.2⟩

def StateInvariant (state : State) : Prop := ∀s,state.session=some s → SessionInvariant s

theorem step_invariant (a b : State) (hs : StateInvariant a) (step : Step a b) : StateInvariant b := by
  cases step with
  | start journal X c r input hc hlow hhigh heven hi =>
    intro s he
    have eq : s=startSession journal X c r := (Option.some.inj he).symm
    subst s
    exact start_invariant journal X c r hc hhigh
  | claim journal s actor =>
    intro t ht
    have eq : t=claim s actor := (Option.some.inj ht).symm
    subst t
    exact claim_invariant s actor (hs s rfl)
  | commit journal s actor t r hactor hworker hfatal he =>
    intro u hu
    have eq : u=commit s actor r := (Option.some.inj hu).symm
    subst u
    exact commit_invariant s actor t r (hs s rfl) hactor hworker
  | finish journal s hworkers hfatal => intro s hs; contradiction
  | interrupt state retained => intro s hs; contradiction

theorem reachable_invariant (state : State) (hr : Reachable state) : StateInvariant state := by
  induction hr with
  | empty => intro s hs; contradiction
  | @step a b ha hs ih => exact step_invariant a b ih hs

theorem reachable_cursor_bound (state : State) (s : Session)
    (hr : Reachable state) (hs : state.session=some s) :
    s.nextJob≤s.pending.length+s.config.gpuCount := by
  have hi:=(reachable_invariant state hr) s hs
  have he:=exitedCount_le s.workers s.config.gpuCount
  have hb:=hi.2.2.2
  omega

theorem reachable_cursor_u64 (state : State) (s : Session)
    (hr : Reachable state) (hs : state.session=some s) : s.nextJob<2^64 := by
  have hi:=(reachable_invariant state hr) s hs
  have hb:=reachable_cursor_bound state s hr hs
  have hg : s.config.gpuCount≤1024 := hi.1.2.2.2.2.2.2.2.2.2.2.2
  have hX:=hi.2.1
  have hp:=hi.2.2.1
  omega


theorem reachable_cursor_numeric (state : State) (s : Session)
    (hr : Reachable state) (hs : state.session=some s) : s.nextJob≤10^18+1024 := by
  have hi:=(reachable_invariant state hr) s hs
  have hb:=reachable_cursor_bound state s hr hs
  have hg : s.config.gpuCount≤1024 := hi.1.2.2.2.2.2.2.2.2.2.2.2
  have hX:=hi.2.1
  have hp:=hi.2.2.1
  omega

def atomicNext64 (old : BitVec 64) : BitVec 64 × BitVec 64 := (old,old+1)

/-- The physical atomic fetch-add returns the old job index and stores its
natural-number successor, including the terminating out-of-range claim. -/
theorem reachable_atomicNext64_exact (state : State) (s : Session)
    (hr : Reachable state) (hs : state.session=some s) :
    (atomicNext64 (BitVec.ofNat 64 s.nextJob)).1.toNat=s.nextJob ∧
      (atomicNext64 (BitVec.ofNat 64 s.nextJob)).2.toNat=s.nextJob+1 := by
  have hb:=reachable_cursor_numeric state s hr hs
  simp only [atomicNext64,BitVec.toNat_add,BitVec.toNat_ofNat]
  change s.nextJob%2^64=s.nextJob ∧ (s.nextJob%2^64+1)%2^64=s.nextJob+1
  omega

end Gilbreath.HostCounter
