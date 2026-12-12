import Gilbreath.HostCoverage

namespace Gilbreath.CheckpointHistory
open Gilbreath.Trace Gilbreath.HostCoverage

/-- A journal entry carries the exact mathematical projection of one source
SuperSegResult line. Parsing and persistence must preserve that projection. -/
def Produced (execute : Nat → Config → Task → Record → Prop) (r : Record) : Prop :=
  ∃ X c t, ConfigValid c ∧ t ∈ tasks X c.nseg 0 S ∧ execute X c t r

/-- Verified provenance starts empty. Entries can only be appended by modeled
computations. A crash may retain a durable prefix; it cannot invent a record.
Resuming does not add a constructor that accepts unchecked external entries. -/
inductive JournalFromEmpty (execute : Nat → Config → Task → Record → Prop) : List Record → Prop
  | empty : JournalFromEmpty execute []
  | append {journal : List Record} (r : Record) :
      JournalFromEmpty execute journal → Produced execute r →
      JournalFromEmpty execute (journal ++ [r])
  | durablePrefix {journal : List Record} (n : Nat) :
      JournalFromEmpty execute journal → JournalFromEmpty execute (journal.take n)

theorem journal_records_produced {execute : Nat → Config → Task → Record → Prop}
    {journal : List Record} (h : JournalFromEmpty execute journal) :
    ∀ r ∈ journal, Produced execute r := by
  induction h with
  | empty => simp
  | append r h hr ih =>
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact ih q hq
    · have he : q=r := by simpa only [List.mem_singleton] using hq
      exact he ▸ hr
  | durablePrefix n h ih =>
    intro r hr
    exact ih r (List.mem_of_mem_take hr)

/-- Source resume filter: flags, array-index range, and all three endpoints. -/
def accepts (X nseg : Nat) (r : Record) : Bool :=
  r.unresolved == 0 && r.overflow == 0 &&
  match (tasks X nseg 0 S)[r.sid]? with
  | none => false
  | some t => r.coreL == t.coreL && r.coreH == coreH X t && r.haloH == haloH X t

/-- std::map assignment: a later accepted duplicate replaces the earlier one. -/
def put (completed : List Record) (r : Record) : List Record :=
  r :: completed.filter (fun q => q.sid != r.sid)

def load (X nseg : Nat) (journal : List Record) (completed : List Record := []) : List Record :=
  journal.foldl (fun state r => if accepts X nseg r then put state r else state) completed

theorem put_mem (completed : List Record) (r q : Record) :
    q ∈ put completed r ↔ q=r ∨ q ∈ completed ∧ q.sid ≠ r.sid := by
  simp [put]

theorem load_origin (X nseg : Nat) (journal completed : List Record) :
    ∀ r ∈ load X nseg journal completed, r ∈ completed ∨ r ∈ journal := by
  induction journal generalizing completed with
  | nil => simp [load]
  | cons q rest ih =>
    intro r hr
    change r ∈ load X nseg rest (if accepts X nseg q then put completed q else completed) at hr
    rcases ih _ r hr with h | h
    · by_cases ha : accepts X nseg q=true
      · rw [ite_eq_left ha] at h
        rcases (put_mem completed q r).mp h with h | h
        · exact Or.inr (List.mem_cons.mpr (Or.inl h))
        · exact Or.inl h.1
      · rw [ite_eq_right ha] at h
        exact Or.inl h
    · exact Or.inr (List.mem_cons.mpr (Or.inr h))

theorem load_accepted (X nseg : Nat) (journal completed : List Record)
    (hc : ∀ r ∈ completed, accepts X nseg r=true) :
    ∀ r ∈ load X nseg journal completed, accepts X nseg r=true := by
  induction journal generalizing completed with
  | nil => exact hc
  | cons q rest ih =>
    change ∀ r ∈ load X nseg rest (if accepts X nseg q then put completed q else completed), _
    apply ih
    intro r hr
    by_cases ha : accepts X nseg q=true
    · rw [ite_eq_left ha] at hr
      rcases (put_mem completed q r).mp hr with hr | hr
      · exact hr ▸ ha
      · exact hc r hr.1
    · rw [ite_eq_right ha] at hr
      exact hc r hr

theorem accepts_geometry (X nseg : Nat) (r : Record) (h : accepts X nseg r=true) :
    r.unresolved=0 ∧ r.overflow=0 ∧ ∃ t,
      (tasks X nseg 0 S)[r.sid]?=some t ∧
      r.coreL=t.coreL ∧ r.coreH=coreH X t ∧ r.haloH=haloH X t := by
  unfold accepts at h
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  rcases h with ⟨⟨hz,ho⟩,h⟩
  cases ht : (tasks X nseg 0 S)[r.sid]? with
  | none => simp only [ht] at h; contradiction
  | some t =>
    rw [ht] at h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    exact ⟨hz,ho,t,rfl,h.1.1,h.1.2,h.2⟩

/-- Reuse is justified by the original computation, never by the shape filter. -/
theorem resumed_records_produced {execute : Nat → Config → Task → Record → Prop}
    (X nseg : Nat) (journal : List Record) (h : JournalFromEmpty execute journal) :
    ∀ r ∈ load X nseg journal, Produced execute r := by
  intro r hr
  rcases load_origin X nseg journal [] r hr with hr | hr
  · contradiction
  · exact journal_records_produced h r hr

/-- Generic invariant transport. The application must instantiate execute with
its source operational model and prove the invariant for that model. -/
theorem history_preserves {execute : Nat → Config → Task → Record → Prop}
    (P : Record → Prop)
    (fresh : ∀ X c t r, ConfigValid c → t ∈ tasks X c.nseg 0 S → execute X c t r → P r)
    (X nseg : Nat) (journal : List Record) (h : JournalFromEmpty execute journal) :
    ∀ r ∈ load X nseg journal, P r := by
  intro r hr
  obtain ⟨Y,c,t,hc,ht,he⟩ := resumed_records_produced X nseg journal h r hr
  exact fresh Y c t r hc ht he

end Gilbreath.CheckpointHistory
