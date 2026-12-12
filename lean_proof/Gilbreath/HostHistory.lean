import Gilbreath.ModeledProgram
import Gilbreath.InitialProgram
import Gilbreath.CheckpointHistory

set_option maxRecDepth 10000

namespace Gilbreath.HostHistory
open Gilbreath.Trace Gilbreath.HostCoverage Gilbreath.CheckpointHistory

structure Frontier where
  sid : Nat
  H : Nat
  count : Nat
  K : Nat
  G : Nat
  maxGap : Nat
  previousFirst : Nat
  previousLast : Nat
  previousCount : Nat
  seen : List Record

def initialFrontier (r : Initial) : Frontier :=
  ⟨0,S,r.corePrimes,r.kWindow,r.coreMaxK,r.maxGap,r.haloFirstP,r.haloLastP,r.haloPrimes,[]⟩
def findRecord (sid : Nat) (completed : List Record) : Option Record :=
  completed.find? (fun r => r.sid==sid)
def seamPassed (f : Frontier) (r : Record) : Bool :=
  r.coreL==f.H && r.firstP==f.previousFirst && r.firstSegLastP==f.previousLast &&
  r.firstSegCount==f.previousCount && r.unresolved==0 && r.overflow==0
def countRecord (f : Frontier) (r : Record) : Frontier :=
  {f with
    H := r.coreH
    count := f.count+r.corePrimes
    K := max f.K r.kWindow
    G := max f.G r.coreMaxK
    maxGap := max f.maxGap r.maxGap}
def acceptRecord (f : Frontier) (r : Record) : Frontier :=
  let f:=countRecord f r
  {f with
    sid := f.sid+1
    seen := f.seen++[r]
    previousFirst := if r.coreH<r.haloH then r.haloFirstP else f.previousFirst
    previousLast := if r.coreH<r.haloH then r.haloLastP else f.previousLast
    previousCount := if r.coreH<r.haloH then r.haloPrimes else f.previousCount}
structure Advanced where
  frontier : Frontier
  completed : List Record
  fatal : Bool

/-- Source lookup, seam/error checks, updates, current-K halo check, erase and repeat. -/
def advance (taskCount : Nat) (f : Frontier) (completed : List Record) : Advanced :=
  if f.sid<taskCount then
    match findRecord f.sid completed with
    | none => ⟨f,completed,false⟩
    | some r =>
      if !seamPassed f r then ⟨f,completed,true⟩
      else if r.coreH<r.haloH ∧ r.haloPrimes<(countRecord f r).K then
        ⟨countRecord f r,completed,true⟩
      else advance taskCount (acceptRecord f r) (completed.filter (fun q=>q.sid != f.sid))
  else ⟨f,completed,false⟩
termination_by taskCount-f.sid
decreasing_by simp only [acceptRecord,countRecord];omega

inductive Worker where
  | idle
  | busy (task : Task)
  | exited
  deriving DecidableEq
structure Session where
  X : Nat
  config : Config
  initial : Initial
  frontier : Frontier
  completed : List Record
  pending : List Task
  nextJob : Nat
  workers : Nat → Worker
  fatal : Bool
structure State where
  journal : List Record
  session : Option Session
def empty : State := ⟨[],none⟩
def assembleStart (X : Nat) (c : Config) (initial : Initial) (ts : List Task) (a : Advanced) : Session :=
  ⟨X,c,initial,a.frontier,a.completed,
    ts.filter (fun t=>a.frontier.sid≤t.sid && (findRecord t.sid a.completed).isNone),
    0,(fun _=>.idle),a.fatal⟩
def startSession (journal : List Record) (X : Nat) (c : Config) (initial : Initial) : Session :=
  assembleStart X c initial (tasks X c.nseg 0 S)
    (advance (tasks X c.nseg 0 S).length (initialFrontier initial) (load X c.nseg journal))
def updateWorker (workers : Nat → Worker) (actor : Nat) (value : Worker) : Nat → Worker :=
  fun i=>if i=actor then value else workers i
/-- Atomic next_job claim; an idle worker exits after an out-of-range claim. -/
def claim (s : Session) (actor : Nat) : Session :=
  if actor<s.config.gpuCount ∧ s.workers actor=.idle ∧ s.fatal=false then
    let work:=match s.pending[s.nextJob]? with | none=>Worker.exited | some t=>.busy t
    {s with nextJob:=s.nextJob+1,workers:=updateWorker s.workers actor work}
  else s
def applyAdvanced (s : Session) (actor : Nat) (a : Advanced) : Session :=
  {s with
    frontier := a.frontier
    completed := a.completed
    fatal := a.fatal
    workers := updateWorker s.workers actor .idle}
def commit (s : Session) (actor : Nat) (r : Record) : Session :=
  applyAdvanced s actor (advance (tasks s.X s.config.nseg 0 S).length s.frontier (put s.completed r))

/-- Only an assigned worker appends its computed result under the host lock.
Interruption may retain a prefix; it cannot remove an earlier retained record. -/
inductive Step : State → State → Prop
  | start (journal : List Record) (X : Nat) (c : Config) (r : Initial)
      (a : Gilbreath.InitialProgram.Inputs X) :
      ConfigValid c → 2*S<X → X≤10^18 → X%2=0 →
      Gilbreath.InitialProgram.Executes X a r →
      Step ⟨journal,none⟩ ⟨journal,some (startSession journal X c r)⟩
  | claim (journal : List Record) (s : Session) (actor : Nat) :
      Step ⟨journal,some s⟩ ⟨journal,some (HostHistory.claim s actor)⟩
  | commit (journal : List Record) (s : Session) (actor : Nat) (t : Task) (r : Record) :
      actor<s.config.gpuCount → s.workers actor=.busy t → s.fatal=false →
      Gilbreath.ModeledProgram.Emit s.X s.config t r →
      Step ⟨journal,some s⟩ ⟨journal++[r],some (HostHistory.commit s actor r)⟩
  | finish (journal : List Record) (s : Session) :
      (∀actor,actor<s.config.gpuCount → s.workers actor=.exited) → s.fatal=false →
      Step ⟨journal,some s⟩ ⟨journal,none⟩
  | interrupt (state : State) (retained : Nat) :
      Step state ⟨state.journal.take retained,none⟩
inductive Reachable : State → Prop
  | empty : Reachable empty
  | step {a b : State} : Reachable a → Step a b → Reachable b

local notation "Good" => Produced Gilbreath.ModeledProgram.Emit
def SessionGood (s : Session) : Prop :=
  (∃ a : Gilbreath.InitialProgram.Inputs s.X,Gilbreath.InitialProgram.Executes s.X a s.initial) ∧
  (∀r∈s.frontier.seen,Good r) ∧ (∀r∈s.completed,Good r)
def Invariant (state : State) : Prop :=
  JournalFromEmpty Gilbreath.ModeledProgram.Emit state.journal ∧
  ∀s,state.session=some s → SessionGood s

theorem findRecord_mem (sid : Nat) (rs : List Record) (r : Record)
    (h : findRecord sid rs=some r) : r∈rs := List.mem_of_find?_eq_some h

theorem advance_good (taskCount : Nat) (f : Frontier) (completed : List Record)
    (hf : ∀r∈f.seen,Good r) (hc : ∀r∈completed,Good r) :
    (∀r∈(advance taskCount f completed).frontier.seen,Good r) ∧
    (∀r∈(advance taskCount f completed).completed,Good r) := by
  fun_induction advance taskCount f completed with
  | case1 f completed hsid hfind => exact ⟨hf,hc⟩
  | case2 f completed hsid r hfind hseam => exact ⟨hf,hc⟩
  | case3 f completed hsid r hfind hseam hhalo => exact ⟨hf,hc⟩
  | case4 f completed hsid r hfind hseam hhalo ih =>
    simp only [List.unattach_filter,List.unattach_attach] at ih
    apply ih
    · intro q hq
      change q∈f.seen++[r] at hq
      rcases List.mem_append.mp hq with hq | hq
      · exact hf q hq
      · have he : q=r := by simpa only [List.mem_singleton] using hq
        subst q
        exact hc r (findRecord_mem _ _ _ hfind)
    · intro q hq
      exact hc q (List.mem_filter.mp hq).1
  | case5 f completed hsid => exact ⟨hf,hc⟩

theorem assembleStart_good (X : Nat) (c : Config) (r : Initial) (ts : List Task) (a : Advanced)
    (hi : ∃b : Gilbreath.InitialProgram.Inputs X,Gilbreath.InitialProgram.Executes X b r)
    (hf : ∀r∈a.frontier.seen,Good r) (hc : ∀r∈a.completed,Good r) :
    SessionGood (assembleStart X c r ts a) := ⟨hi,hf,hc⟩

theorem applyAdvanced_good (s : Session) (actor : Nat) (a : Advanced)
    (hi : ∃b : Gilbreath.InitialProgram.Inputs s.X,Gilbreath.InitialProgram.Executes s.X b s.initial)
    (hf : ∀r∈a.frontier.seen,Good r) (hc : ∀r∈a.completed,Good r) :
    SessionGood (applyAdvanced s actor a) := ⟨hi,hf,hc⟩

theorem startSession_good (journal : List Record) (X : Nat) (c : Config) (r : Initial)
    (hj : JournalFromEmpty Gilbreath.ModeledProgram.Emit journal)
    (hi : ∃a : Gilbreath.InitialProgram.Inputs X,Gilbreath.InitialProgram.Executes X a r) :
    SessionGood (startSession journal X c r) := by
  have hc := resumed_records_produced X c.nseg journal hj
  have ha := advance_good (tasks X c.nseg 0 S).length (initialFrontier r)
    (load X c.nseg journal) (by simp [initialFrontier]) hc
  exact assembleStart_good X c r _ _ hi ha.1 ha.2

theorem claim_good (s : Session) (actor : Nat) (h : SessionGood s) :
    SessionGood (claim s actor) := by
  unfold claim
  split <;> exact h

theorem commit_good (s : Session) (actor : Nat) (r : Record)
    (h : SessionGood s) (hr : Good r) : SessionGood (commit s actor r) := by
  have hp : ∀q∈put s.completed r,Good q := by
    intro q hq
    rcases (put_mem s.completed r q).mp hq with he | hq
    · exact he ▸ hr
    · exact h.2.2 q hq.1
  have ha := advance_good (tasks s.X s.config.nseg 0 S).length s.frontier (put s.completed r) h.2.1 hp
  exact applyAdvanced_good s actor _ h.1 ha.1 ha.2

theorem invariant_step (a b : State) (ha : Invariant a) (step : Step a b) : Invariant b := by
  cases step with
  | start journal X c r a hc hlow hhigh heven hi =>
    refine ⟨ha.1,?_⟩
    intro s hs
    have he : s=startSession journal X c r := (Option.some.inj hs).symm
    subst s
    exact startSession_good journal X c r ha.1 ⟨a,hi⟩
  | claim journal s actor =>
    refine ⟨ha.1,?_⟩
    intro t ht
    have he : t=claim s actor := (Option.some.inj ht).symm
    subst t
    exact claim_good s actor (ha.2 s rfl)
  | commit journal s actor t r hactor hworker hfatal he =>
    have hr : Good r := ⟨s.X,s.config,t,he.1,he.2.2.1,he⟩
    refine ⟨JournalFromEmpty.append r ha.1 hr,?_⟩
    intro u hu
    have hu' : u=commit s actor r := (Option.some.inj hu).symm
    subst u
    exact commit_good s actor r (ha.2 s rfl) hr
  | finish journal s hworkers hfatal => exact ⟨ha.1,by intro s hs;contradiction⟩
  | interrupt state retained => exact ⟨JournalFromEmpty.durablePrefix retained ha.1,by intro s hs;contradiction⟩

theorem reachable_invariant (state : State) (h : Reachable state) : Invariant state := by
  induction h with
  | empty => exact ⟨JournalFromEmpty.empty,by intro s hs;contradiction⟩
  | @step a b ha hs ih => exact invariant_step a b ih hs

/-- Source-produced final frontier and CPU output, all workers exited.
The stronger retrospective certificate checks are deliberately separate. -/
def CompletedExecution (X : Nat) (c : Config) (trace : RunTrace) : Prop :=
  ∃state s,Reachable state ∧ state.session=some s ∧ s.X=X ∧ s.config=c ∧
    s.initial=trace.initial ∧ s.frontier.seen=trace.records ∧ s.fatal=false ∧
    ∀actor,actor<s.config.gpuCount → s.workers actor=.exited

theorem completed_outputs (X : Nat) (c : Config) (trace : RunTrace)
    (h : CompletedExecution X c trace) :
    (∃a : Gilbreath.InitialProgram.Inputs X,Gilbreath.InitialProgram.Executes X a trace.initial) ∧
    ∀r∈trace.records,Produced Gilbreath.ModeledProgram.Emit r := by
  obtain ⟨state,s,hr,hs,hX,hc,hi,hseen,hfatal,hworkers⟩ := h
  have inv := (reachable_invariant state hr).2 s hs
  subst X
  unfold SessionGood at inv
  rw [hi,hseen] at inv
  exact ⟨inv.1,inv.2.1⟩

end Gilbreath.HostHistory
