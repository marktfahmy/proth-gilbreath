import Gilbreath.Phase1Sieve

namespace Gilbreath.Extraction

/-- Source unsigned subtraction is represented here only on increasing inputs. -/
def halfGap (a b : Nat) : Nat := (b-a)/2

def link : Option Nat → Option Nat → List Nat
  | some a, some b => [halfGap a b]
  | _, _ => []

/-- Last nonempty extraction metadata, preserving the predecessor across empty slices. -/
def lastAfter (prev : Option Nat) : List Nat → Option Nat
  | [] => prev
  | p :: ps => lastAfter (some p) ps

/-- Sequential ordered writes made by a slice, including the incoming boundary slot. -/
def gapsFrom (prev : Option Nat) : List Nat → List Nat
  | [] => []
  | p :: ps => link prev (some p) ++ gapsFrom (some p) ps

def halfGaps (ps : List Nat) : List Nat := gapsFrom none ps

theorem lastAfter_append (prev : Option Nat) (xs ys : List Nat) :
    lastAfter prev (xs++ys) = lastAfter (lastAfter prev xs) ys := by
  induction xs generalizing prev with
  | nil => rfl
  | cons x xs ih => exact ih (some x)

theorem gapsFrom_append (prev : Option Nat) (xs ys : List Nat) :
    gapsFrom prev (xs++ys) = gapsFrom prev xs ++ gapsFrom (lastAfter prev xs) ys := by
  induction xs generalizing prev with
  | nil => simp [gapsFrom, lastAfter]
  | cons x xs ih => simp only [List.cons_append, gapsFrom, lastAfter, ih, List.append_assoc]

/-- Source slice scan and skip-empty boundary stitching, expressed in write order. -/
def extractChunks (prev : Option Nat) : List (List Nat) → List Nat
  | [] => []
  | xs :: rest => gapsFrom prev xs ++ extractChunks (lastAfter prev xs) rest

def flatten : List (List Nat) → List Nat
  | [] => []
  | xs :: rest => xs ++ flatten rest

theorem extractChunks_exact (prev : Option Nat) (chunks : List (List Nat)) :
    extractChunks prev chunks = gapsFrom prev (flatten chunks) := by
  induction chunks generalizing prev with
  | nil => rfl
  | cons xs rest ih => simp only [extractChunks, flatten, ih, gapsFrom_append]

theorem empty_chunk_skipped (prev : Option Nat) (rest : List (List Nat)) :
    extractChunks prev ([]::rest) = extractChunks prev rest := by
  simp [extractChunks, gapsFrom, lastAfter]

/-- Look ahead exactly as the source's next nonempty thread/segment metadata scan. -/
def nextFirst : List (List Nat) → Option Nat
  | [] => none
  | [] :: rest => nextFirst rest
  | (p :: _) :: _ => some p

theorem nextFirst_flatten (chunks : List (List Nat)) :
    nextFirst chunks = (flatten chunks).head? := by
  induction chunks with
  | nil => rfl
  | cons xs rest ih => cases xs <;> simp [nextFirst, flatten, ih]

theorem predecessor_split (prev : Option Nat) (xs : List Nat) :
    gapsFrom prev xs = link prev xs.head? ++ halfGaps xs := by
  cases xs with
  | nil => cases prev <;> rfl
  | cons p ps => simp [gapsFrom, halfGaps, link]

theorem lastAfter_nonempty (prev : Option Nat) (p : Nat) (ps : List Nat) :
    lastAfter prev (p::ps) = lastAfter none (p::ps) := by rfl

/-- Source stores internal gaps and then the seam in the preceding nonempty slice's
    last reserved slot. Empty slices own no output slots. -/
def storedChunks : List (List Nat) → List Nat
  | [] => []
  | [] :: rest => storedChunks rest
  | (p::ps) :: rest =>
      halfGaps (p::ps) ++ link (lastAfter none (p::ps)) (nextFirst rest) ++ storedChunks rest

/-- Derives the preceding-slot representation from the sequential source writes. -/
theorem storedChunks_exact (chunks : List (List Nat)) :
    storedChunks chunks = halfGaps (flatten chunks) := by
  induction chunks with
  | nil => rfl
  | cons xs rest ih =>
    cases xs with
    | nil => simpa [storedChunks, flatten] using ih
    | cons p ps =>
      rw [storedChunks, ih, nextFirst_flatten]
      change halfGaps (p::ps) ++ link (lastAfter none (p::ps)) (flatten rest).head? ++
        halfGaps (flatten rest) = gapsFrom none ((p::ps) ++ flatten rest)
      rw [gapsFrom_append, predecessor_split (lastAfter none (p::ps)) (flatten rest)]
      simp only [halfGaps, List.append_assoc]

/-- Two levels mirror thread extraction followed by segment compaction. -/
def compactSegments (segments : List (List (List Nat))) : List Nat :=
  storedChunks (segments.map flatten)

theorem compactSegments_exact (segments : List (List (List Nat))) :
    compactSegments segments = halfGaps (flatten (segments.map flatten)) :=
  storedChunks_exact _

/-- Metadata offsets are cumulative prime counts, as in main.cu:462-478. -/
def primeOffset (chunks : List (List Nat)) (n : Nat) : Nat :=
  ((chunks.take n).map List.length).sum

theorem source_slot (offset count : Nat) (h : 0<count) :
    offset + (count-1) + 1 = offset+count := by omega

/-- A nonempty nonfinal slice contributes count slots; the final slice count-1. -/
theorem gapsFrom_length (prev : Option Nat) (xs : List Nat) :
    (gapsFrom prev xs).length = xs.length - (if prev.isSome then 0 else 1) := by
  induction xs generalizing prev with
  | nil => simp [gapsFrom]
  | cons p ps ih =>
    cases prev <;> simp [gapsFrom, link, ih] <;> omega

theorem halfGaps_length (xs : List Nat) : (halfGaps xs).length = xs.length-1 := by
  simpa [halfGaps] using gapsFrom_length none xs

/-- Exact host formula, including an empty halo and empty core. -/
def coreGapCount (hasHalo : Bool) (corePrimes haloPrimes : Nat) : Nat :=
  if hasHalo && decide (0<haloPrimes) then corePrimes else corePrimes-1

theorem coreGapCount_with_halo (core halo : List Nat) (hh : halo ≠ []) :
    coreGapCount true core.length halo.length = core.length := by
  simp [coreGapCount, List.length_pos_iff.mpr hh]

theorem coreGapCount_without_halo (core : List Nat) :
    coreGapCount false core.length 0 = (halfGaps core).length := by
  simp [coreGapCount, halfGaps_length]

/-- Exact source rejection conditions for one extracted gap. -/
def GapValid (a b : Nat) : Prop := a<b ∧ (b-a)%2=0 ∧ b-a≤4096

instance (a b : Nat) : Decidable (GapValid a b) := by unfold GapValid; infer_instance

theorem narrowing_exact (a b : Nat) (h : GapValid a b) :
    0<halfGap a b ∧ halfGap a b≤2048 ∧ 2*halfGap a b=b-a ∧
    (BitVec.ofNat 16 (halfGap a b)).toNat = halfGap a b := by
  have hg := Gilbreath.Phase1.gap_half_exact a b h.1 h.2.1 h.2.2
  refine ⟨hg.1, hg.2.1, hg.2.2, ?_⟩
  simp only [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by unfold halfGap at *; omega)

/-- Each emitted pair, rather than merely segment endpoints, must pass the guards. -/
def allGapsValid (prev : Option Nat) : List Nat → Prop
  | [] => True
  | p::ps => (match prev with | none => True | some q => GapValid q p) ∧
      allGapsValid (some p) ps

/-- Runtime overflow OR is false precisely when all sequential pair guards pass. -/
def overflow (prev : Option Nat) : List Nat → Bool
  | [] => false
  | p::ps => (match prev with | none => false | some q => !decide (GapValid q p)) ||
      overflow (some p) ps

theorem overflow_false_iff (prev : Option Nat) (ps : List Nat) :
    overflow prev ps = false ↔ allGapsValid prev ps := by
  induction ps generalizing prev with
  | nil => simp [overflow, allGapsValid]
  | cons p ps ih => cases prev <;> simp [overflow, allGapsValid, ih]

theorem emitted_bounds (prev : Option Nat) (ps : List Nat)
    (h : allGapsValid prev ps) :
    ∀ g ∈ gapsFrom prev ps, 0<g ∧ g≤2048 := by
  induction ps generalizing prev with
  | nil => simp [gapsFrom]
  | cons p ps ih =>
    intro g hg
    simp only [gapsFrom, List.mem_append] at hg
    rcases hg with hg | hg
    · cases prev with
      | none => simp [link] at hg
      | some q =>
        simp only [link, List.mem_singleton] at hg
        subst g
        have hn := narrowing_exact q p h.1
        exact ⟨hn.1, hn.2.1⟩
    · exact ih (some p) h.2 g hg

theorem flatten_length (chunks : List (List Nat)) :
    (flatten chunks).length = (chunks.map List.length).sum := by
  induction chunks with
  | nil => rfl
  | cons xs rest ih => simp [flatten, ih]

theorem primeOffset_exact (chunks : List (List Nat)) (n : Nat) :
    primeOffset chunks n = (flatten (chunks.take n)).length := by
  simp [primeOffset, flatten_length]

/-- Source thread and segment output index is the cumulative number of earlier
    primes, including zero contributions from empty slices. -/
theorem prefix_slot_start (earlier : List (List Nat)) (p : Nat) :
    (halfGaps (flatten earlier ++ [p])).length = (flatten earlier).length := by
  rw [halfGaps_length, List.length_append]
  simp

theorem empty_metadata_no_slots (earlier suffix : List (List Nat)) :
    flatten (earlier ++ [[]] ++ suffix) = flatten (earlier ++ suffix) := by
  induction earlier with
  | nil => rfl
  | cons xs rest ih => simp only [List.cons_append, flatten, ih]

/-- Capacity is a separate source guard: a segment stores at most one slot per prime. -/
theorem segment_capacity (ps : List Nat) (cap : Nat) (h : ps.length≤cap) :
    (halfGaps ps).length≤cap := by rw [halfGaps_length]; omega

theorem stored_output_bounds (chunks : List (List Nat))
    (h : allGapsValid none (flatten chunks)) :
    ∀ g ∈ storedChunks chunks, 0<g ∧ g≤2048 := by
  rw [storedChunks_exact]
  exact emitted_bounds none (flatten chunks) h

theorem lastAfter_some (p : Nat) (ps : List Nat) :
    (lastAfter (some p) ps).isSome = true := by
  induction ps generalizing p with
  | nil => rfl
  | cons x xs ih => exact ih x

/-- The core includes the seam to a real halo, but never the halo-internal gaps. -/
theorem core_prefix_exact (p q : Nat) (ps qs : List Nat) :
    (halfGaps ((p::ps) ++ (q::qs))).take (coreGapCount true (p::ps).length (q::qs).length) =
    halfGaps (p::ps) ++ link (lastAfter none (p::ps)) (some q) := by
  have hl : (halfGaps (p::ps) ++ link (lastAfter none (p::ps)) (some q)).length =
      (p::ps).length := by
    have hs : (lastAfter none (p::ps)).isSome = true := lastAfter_some p ps
    cases he : lastAfter none (p::ps) with
    | none => simp [he] at hs
    | some a => simp [List.length_append, halfGaps_length, link]
  have hg : halfGaps ((p::ps) ++ (q::qs)) =
      (halfGaps (p::ps) ++ link (lastAfter none (p::ps)) (some q)) ++ halfGaps (q::qs) := by
    unfold halfGaps
    rw [gapsFrom_append, predecessor_split (lastAfter none (p::ps)) (q::qs)]
    simp only [List.head?_cons, halfGaps, List.append_assoc]
  rw [coreGapCount_with_halo (p::ps) (q::qs) (by simp), hg]
  exact List.take_left' hl

end Gilbreath.Extraction
