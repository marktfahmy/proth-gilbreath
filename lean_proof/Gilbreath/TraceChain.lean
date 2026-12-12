import Gilbreath.TaskGeometry

namespace Gilbreath.TraceChain
open Gilbreath.Trace Gilbreath.HostCoverage

inductive Pairs (R : α → β → Prop) : List α → List β → Prop
  | nil : Pairs R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} :
      R a b → Pairs R as bs → Pairs R (a::as) (b::bs)

def Matches (X : Nat) (t : Task) (r : Record) : Prop :=
  r.sid=t.sid ∧ r.coreL=t.coreL ∧ r.coreH=coreH X t ∧ r.haloH=haloH X t

theorem chain_cons_fields (X span sid L pf pl pc : Nat) (r : Record) (rs : List Record)
    (h : chainCheck X span sid L pf pl pc (r::rs)=true) :
    r.sid=sid ∧ r.coreL=L ∧ r.coreH=min X (L+span) ∧
    r.haloH=min X (r.coreH+segInts) ∧
    chainCheck X span (sid+1) r.coreH r.haloFirstP r.haloLastP r.haloPrimes rs=true := by
  simp only [chainCheck,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hs,hL⟩,hH⟩,hhalo⟩,_⟩,_⟩,_⟩,hrest⟩
  exact ⟨hs,hL,hH,by rw [hH];exact hhalo,hrest⟩

theorem chain_at_target_empty (X span sid pf pl pc : Nat) (rs : List Record)
    (h : chainCheck X span sid X pf pl pc rs=true)
    (valid : ∀ r ∈ rs, r.coreL<r.coreH) : rs=[] := by
  cases rs with
  | nil => rfl
  | cons r rest =>
    have hh := chain_cons_fields X span sid X pf pl pc r rest h
    have hv := valid r (by simp)
    rw [hh.2.1,hh.2.2.1] at hv
    omega

/-- A complete checked frontier chain has exactly one record per generated task.
This is derived from the source task geometry and the structural checker. -/
theorem chain_task_pairs (X nseg sid L pf pl pc : Nat) (rs : List Record)
    (hn : 2≤nseg) (h : chainCheck X (span nseg) sid L pf pl pc rs=true)
    (valid : ∀ r ∈ rs, r.coreL<r.coreH) :
    Pairs (Matches X) (tasks X nseg sid L) rs := by
  induction rs generalizing sid L pf pl pc with
  | nil =>
    have he : L=X := by simpa only [chainCheck,beq_iff_eq] using h
    rw [he,tasks_done X nseg sid X (by omega)]
    exact Pairs.nil
  | cons r rs ih =>
    have hh := chain_cons_fields X (span nseg) sid L pf pl pc r rs h
    have hv := valid r (by simp)
    have hL : L<X := by rw [hh.2.1,hh.2.2.1] at hv;omega
    rw [tasks_step X nseg sid L hn hL]
    have he : r.coreH=coreH X (makeTask X nseg sid L) := by
      rw [task_core_endpoint X nseg sid L hn hL]
      exact hh.2.2.1
    refine Pairs.cons ⟨hh.1,hh.2.1,he,?_⟩ ?_
    · rw [task_halo_endpoint,←he]
      exact hh.2.2.2.1
    · have hrest : ∀ q∈rs,q.coreL<q.coreH := fun q hq=>valid q (List.mem_cons_of_mem _ hq)
      by_cases hr : rawH (makeTask X nseg sid L)≤X
      · have hnext : r.coreH=rawH (makeTask X nseg sid L) := by
          rw [he,coreH,Nat.min_eq_right hr]
        have hi := ih (sid+1) r.coreH r.haloFirstP r.haloLastP r.haloPrimes hh.2.2.2.2 hrest
        rwa [hnext] at hi
      · have hnext : r.coreH=X := by rw [he,coreH,Nat.min_eq_left (by omega)]
        have hchain := hh.2.2.2.2
        rw [hnext] at hchain
        have hz := chain_at_target_empty X (span nseg) (sid+1) r.haloFirstP r.haloLastP r.haloPrimes rs hchain hrest
        rw [hz,tasks_done X nseg (sid+1) _ (by omega)]
        exact Pairs.nil

theorem certificate_task_pairs (X : Nat) (c : Config) (trace : RunTrace)
    (h : CertificateConditions X c trace) :
    Pairs (Matches X) (tasks X c.nseg 0 S) trace.records := by
  rcases h with ⟨hc,_,_,_,_,_,_,_,_,_,_,hr,hchain⟩
  exact chain_task_pairs X c.nseg 0 S trace.initial.haloFirstP trace.initial.haloLastP
    trace.initial.haloPrimes trace.records hc.1 hchain (by
      intro r hm
      rcases (hr r hm).1 with ⟨_,_,_,_,_,_,_,_,hlt,_⟩
      exact hlt)

theorem paired_record (X : Nat) (ts : List Task) (rs : List Record)
    (hp : Pairs (Matches X) ts rs) (t : Task) (ht : t∈ts) :
    ∃ r∈rs,Matches X t r := by
  induction hp with
  | nil => contradiction
  | @cons a b as bs hab hp ih =>
    rcases List.mem_cons.mp ht with he | ht
    · subst t
      exact ⟨b,by simp,hab⟩
    · obtain ⟨r,hr,hm⟩ := ih ht
      exact ⟨r,List.mem_cons_of_mem _ hr,hm⟩

theorem fold_max_initial (rs : List Record) (k : Nat) :
    k≤rs.foldl (fun q r => max q r.kWindow) k := by
  induction rs generalizing k with
  | nil => exact Nat.le_refl k
  | cons r rs ih =>
    have hh := ih (max k r.kWindow)
    simpa only [List.foldl_cons] using Nat.le_trans (Nat.le_max_left _ _) hh

theorem fold_max_member (rs : List Record) (k : Nat) (r : Record) (hr : r∈rs) :
    r.kWindow≤rs.foldl (fun q r => max q r.kWindow) k := by
  induction rs generalizing k with
  | nil => contradiction
  | cons q rs ih =>
    rcases List.mem_cons.mp hr with he | hr
    · subst r
      exact Nat.le_trans (Nat.le_max_right _ _) (fold_max_initial rs (max k q.kWindow))
    · exact ih (max k q.kWindow) hr

theorem finalK_initial (trace : RunTrace) : trace.initial.kWindow≤finalK trace :=
  fold_max_initial trace.records trace.initial.kWindow

theorem finalK_record (trace : RunTrace) (r : Record) (hr : r∈trace.records) :
    r.kWindow≤finalK trace := fold_max_member trace.records trace.initial.kWindow r hr

end Gilbreath.TraceChain
