import Gilbreath.InitialProgram

namespace Gilbreath.SpotCheck
open Gilbreath Gilbreath.Problem Gilbreath.HostCoverage

/-- General CPU interval equality, including empty and reversed intervals. -/
theorem intervalOutput_exact (smallRoot B root L H : Nat) (hB : 2≤B)
    (hsmall : B<(smallRoot+1)*(smallRoot+1)) (hcover : root≤B)
    (hr : H≤(root+1)*(root+1)) :
    CpuInterval.intervalOutput (BaseSieve.generate smallRoot B) root L H=primeInterval L H := by
  have hs := CpuInterval.intervalOutput_sorted (BaseSieve.generate smallRoot B) root L H
  have ht := GpuSieveExecution.primeInterval_ordered L H
  apply List.Perm.eq_of_pairwise (fun a b _ _ h₁ h₂=>by omega) hs ht
  apply (List.perm_ext_iff_of_nodup (hs.imp (by intro a b h;omega))
    (ht.imp (by intro a b h;omega))).mpr
  intro n
  rw [CpuInterval.intervalOutput_mem smallRoot B root L H n hB hsmall hcover hr,
    primeInterval_mem]
  constructor
  · rintro ⟨a,b,c⟩; exact ⟨b,c,a⟩
  · rintro ⟨a,b,c⟩; exact ⟨c,a,b⟩

/-- Source short-circuit guard: size mismatch, then nonempty front/back mismatch. -/
def passed (cpu : List Nat) (count first last : Nat) : Bool :=
  !(cpu.length != count || (!cpu.isEmpty && (cpu.headD 0 != first || cpu.getLast! != last)))

theorem passed_same (cpu : List Nat) : passed cpu cpu.length (cpu.headD 0) cpu.getLast!=true := by
  simp [passed]

theorem lastAfter_getD (xs : List Nat) (prev : Option Nat) :
    (Extraction.lastAfter prev xs).getD 0=xs.getLast?.getD (prev.getD 0) := by
  induction xs generalizing prev with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b rest =>
      simpa [Extraction.lastAfter,List.getLast?_eq_some_getLast] using ih (some a)

theorem lastAfter_last (xs : List Nat) :
    (Extraction.lastAfter none xs).getD 0=xs.getLast! := by
  rw [lastAfter_getD]
  cases xs with
  | nil => rfl
  | cons a xs => simp [List.getLast!,List.getLast?_eq_some_getLast]

/-- If the GPU segment is exact, the literal CPU spot predicate passes. -/
theorem interval_spot_passed (smallRoot B root L H : Nat) (hB : 2≤B)
    (hsmall : B<(smallRoot+1)*(smallRoot+1)) (hcover : root≤B)
    (hr : H≤(root+1)*(root+1)) :
    passed (CpuInterval.intervalOutput (BaseSieve.generate smallRoot B) root L H)
      (primeInterval L H).length ((primeInterval L H).headD 0)
      ((Extraction.lastAfter none (primeInterval L H)).getD 0)=true := by
  rw [intervalOutput_exact smallRoot B root L H hB hsmall hcover hr,lastAfter_last]
  exact passed_same _

/-- The emitted firstP scans nonempty core segments, while firstSegCount and
firstSegLastP refer to segment0. Empty CPU spot vectors skip endpoint reads. -/
theorem passed_chunks (chunks : List (List Nat)) (core : Nat) (hc : 0<core) :
    passed (chunks.headD []) (chunks.headD []).length
      ((Extraction.flatten (chunks.take core)).headD 0)
      ((Extraction.lastAfter none (chunks.headD [])).getD 0)=true := by
  rw [lastAfter_last]
  cases chunks with
  | nil => simp [passed,Extraction.flatten]
  | cons first rest =>
    cases core with
    | zero => omega
    | succ core =>
      cases first with
      | nil => simp [passed]
      | cons p ps => simp [passed,Extraction.flatten]

/-- Exact source first-segment list obtained from the proved Phase1 execution. -/
theorem phase1_first_segment (ps : List Nat) (cover base core halo limit : Nat)
    (cfg : Nat → GpuSieveExecution.Config) (gapCap : Nat)
    (h : Phase1Host.Inputs ps cover base core halo limit cfg) (hc : 0<core+halo) :
    ((Phase1Host.runPhase1 ps base core halo limit cfg gapCap).segments.headD [])=
      primeInterval (30*base) (min limit (30*(base+65536))) := by
  rw [Phase1Host.runPhase1_segments ps cover base core halo limit cfg gapCap h]
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show core+halo≠0 by omega)
  rw [hn]
  simp [Phase1Host.intervalSegments,List.range_succ_eq_map,Phase1Host.segmentByte]

/-- Literal enabled/selected spot-check dispatch, including --spot-every100. -/
def commitGuard (every sid : Nat) (cpu : List Nat) (count first last : Nat) : Bool :=
  if 0<every ∧ sid%every=0 then passed cpu count first last else true

theorem phase1_commit_guard (ps : List Nat) (cover base core halo limit : Nat)
    (cfg : Nat → GpuSieveExecution.Config) (gapCap : Nat)
    (h : Phase1Host.Inputs ps cover base core halo limit cfg) (hc : 0<core)
    (smallRoot B root every sid : Nat) (hB : 2≤B)
    (hsmall : B<(smallRoot+1)*(smallRoot+1)) (hcover : root≤B)
    (hr : min limit (30*(base+65536))≤(root+1)*(root+1)) :
    let r:=Phase1Host.runPhase1 ps base core halo limit cfg gapCap
    commitGuard every sid
      (CpuInterval.intervalOutput (BaseSieve.generate smallRoot B) root (30*base)
        (min limit (30*(base+65536))))
      (r.segments.headD []).length ((Extraction.flatten (r.segments.take core)).headD 0)
      ((Extraction.lastAfter none (r.segments.headD [])).getD 0)=true := by
  dsimp only
  have he := phase1_first_segment ps cover base core halo limit cfg gapCap h (by omega)
  rw [intervalOutput_exact smallRoot B root (30*base) (min limit (30*(base+65536)))
    hB hsmall hcover hr,←he]
  unfold commitGuard
  split
  · exact passed_chunks _ core hc
  · rfl

end Gilbreath.SpotCheck
