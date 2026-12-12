import Gilbreath.SieveBuckets
import Gilbreath.SieveMemory
import Gilbreath.WheelPrimality
import Gilbreath.ExtractionBits
import Gilbreath.HostCoverage
import Gilbreath.BaseSieve

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace Gilbreath.GpuSieveExecution
open Gilbreath.Wheel Gilbreath.Phase1 Gilbreath.Phase1.Buckets
open Gilbreath.Problem Gilbreath.WheelPrimality

/-- Executable host metadata packing, totalized on invalid input residues. -/
def entry (p : Nat) : PrimeProgram := ⟨p/30,⟨toBit (p%30)%8,Nat.mod_lt _ (by decide)⟩⟩

theorem entry_value (p : Nat) (he : Eligible p) : (entry p).value=p := by
  have hb : toBit (p%30)<8 := he
  have hi := inverse_residue_finite ⟨p%30,Nat.mod_lt _ (by decide)⟩ hb
  change residue (toBit (p%30))=p%30 at hi
  simp only [entry,PrimeProgram.value,Nat.mod_eq_of_lt hb,hi]
  omega

/-- Source cutoffs and an explicit complete atomic reservation order. The order
is execution input, not an assertion that its output bitmap is correct. -/
structure Config where
  ppriv : Nat := 256
  pcut : Nat := 98304
  pmed : Nat := 500000
  splitByte : Nat → Nat
  bucketCap : Nat := 524288
  bufferCap : Nat := 176
  rounds : List (List Nat) := []
  reservationOrder : List (List Nat) := []

def endByte (base : Nat) : Nat := base+65536

def tier1aProgram (e : PrimeProgram) (base : Nat) : List Nat :=
  (List.range 256).flatMap (fun tid =>
    tier1aTrace e.pq e.pc.val (base+256*tid) (base+256*tid+256)
      (initialState e.value (30*base)))

def tier1bProgram (e : PrimeProgram) (base : Nat) : List Nat :=
  tier1bTrace e.pq e.pc.val (endByte base) (8*endByte base) (initialState e.value (30*base))

def tier3Program (cfg : Config) (e : PrimeProgram) (base : Nat) : List Nat :=
  if e.value≤cfg.pmed then cyclicTrace e.pq e.pc.val base (cfg.splitByte e.value) (endByte base)
  else intervalTrace e.pq e.pc.val base (endByte base)

def largeEntries (ps : List Nat) : List PrimeProgram :=
  (ps.filter (fun p => 67<p)).map entry

def privateEntries (cfg : Config) (ps : List Nat) : List PrimeProgram :=
  (largeEntries ps).filter (fun e => e.value≤cfg.ppriv)

def atomicEntries (cfg : Config) (ps : List Nat) : List PrimeProgram :=
  (largeEntries ps).filter (fun e => cfg.ppriv<e.value ∧ e.value≤cfg.pcut)

def bucketEntries (cfg : Config) (ps : List Nat) : List PrimeProgram :=
  (largeEntries ps).filter (fun e => cfg.pcut<e.value)

def bucketPrograms (cfg : Config) (ps : List Nat) (base : Nat) : List (List Nat) :=
  (bucketEntries cfg ps).map (fun e => tier3Program cfg e base)

def directHits (cfg : Config) (ps : List Nat) (base : Nat) : List Nat :=
  (privateEntries cfg ps).flatMap (fun e => tier1aProgram e base) ++
  (atomicEntries cfg ps).flatMap (fun e => tier1bProgram e base)

def bucketResult (cfg : Config) : Global Nat :=
  reserveBatches cfg.bucketCap cfg.reservationOrder ⟨0,[],false⟩

def emittedHits (cfg : Config) (ps : List Nat) (base : Nat) : List Nat :=
  directHits cfg ps base ++ (bucketResult cfg).written

def ValidSchedule (cfg : Config) (ps : List Nat) (base : Nat) : Prop :=
  Interleaves (bucketPrograms cfg ps base) cfg.rounds.flatten ∧
    Interleaves (cfg.rounds.map (roundBatches cfg.bufferCap)) cfg.reservationOrder

/-- Every store uses a segment-relative hit. The source byte/word address
maps are applied only after subtraction of the aligned segment base. -/
def markedMemory (cfg : Config) (ps : List Nat) (base : Nat) : Gilbreath.SieveMemory.Memory :=
  Gilbreath.SieveMemory.writeHits ((emittedHits cfg ps base).map (fun h => h-8*base))
    (Gilbreath.SieveMemory.initialMemory base (fun _ => 0))

def clippedMemory (cfg : Config) (ps : List Nat) (base limit : Nat) : Gilbreath.SieveMemory.Memory :=
  (List.range 256).foldl (fun mem tid => Gilbreath.SieveMemory.threadClip base limit tid mem)
    (markedMemory cfg ps base)

/-- Source word bit loop followed by the 256 ordered thread slices. -/
def sourceSegment (basePrimes : List Nat) (baseByte hardLimit : Nat) (cfg : Config) : List Nat :=
  Gilbreath.Extraction.flatten (Gilbreath.Extraction.sourceSegmentLists (30*baseByte)
    (fun tid word => clippedMemory cfg basePrimes baseByte hardLimit (65*tid+word)))

def ProductIn (base finish p x : Nat) : Prop :=
  ∃ q, Eligible q ∧ x=p*q ∧ 30*base≤x ∧ p*p≤x ∧ x<30*finish

theorem tier1aProgram_complete (e : PrimeProgram) (base x : Nat)
    (hp : 71≤e.value) (hpmax : e.value≤1000004096) (hbase : 30*base≤1000000020000000000) :
    x∈(tier1aProgram e base).map decodeHit ↔ ProductIn base (endByte base) e.value x := by
  simp only [tier1aProgram,List.map_flatMap,List.mem_flatMap,List.mem_range]
  constructor
  · rintro ⟨tid,ht,hx⟩
    obtain ⟨q,hq,hprod,hL,hp2,hH⟩ :=
      (tier1a_initialized_complete e.pq e.pc base (base+256*tid) (base+256*tid+256) x
        hp hpmax hbase (by omega) (by omega)).mp hx
    exact ⟨q,hq,hprod,by omega,hp2,by unfold endByte;omega⟩
  · rintro ⟨q,hq,hprod,hL,hp2,hH⟩
    have hr : (x/30-base)<65536 := by unfold endByte at hH;omega
    let tid := (x/30-base)/256
    have ht : tid<256 := by dsimp [tid];omega
    refine ⟨tid,ht,?_⟩
    apply (tier1a_initialized_complete e.pq e.pc base (base+256*tid) (base+256*tid+256) x
      hp hpmax hbase (by omega) (by omega)).mpr
    refine ⟨q,hq,hprod,?_,hp2,?_⟩ <;> dsimp [tid] <;> omega

theorem tier1bProgram_complete (e : PrimeProgram) (base x : Nat)
    (hp : 71≤e.value) (hpmax : e.value≤1000004096) (hbase : 30*base≤1000000020000000000) :
    x∈(tier1bProgram e base).map decodeHit ↔ ProductIn base (endByte base) e.value x :=
  tier1b_initialized_complete e.pq e.pc (30*base) (endByte base) x hp hpmax hbase

theorem tier3Program_complete (cfg : Config) (e : PrimeProgram) (base x : Nat)
    (hp : 71≤e.value) (hpmax : e.value≤1000004096) (hbase : 30*base≤1000000020000000000)
    (hs : base≤cfg.splitByte e.value ∧ cfg.splitByte e.value≤endByte base ∧
      30*cfg.splitByte e.value≤1000000020000000000) :
    x∈(tier3Program cfg e base).map decodeHit ↔ ProductIn base (endByte base) e.value x := by
  unfold tier3Program
  split
  · rw [cyclicTrace_complete e.pq e.pc base _ _ x hp hpmax hbase hs.2.2 hs.1 hs.2.1]
    exact intervalTrace_complete e.pq e.pc base _ x hp hpmax hbase
  · exact intervalTrace_complete e.pq e.pc base _ x hp hpmax hbase

theorem largeEntries_mem (ps : List Nat) (e : PrimeProgram) :
    e∈largeEntries ps ↔ ∃p∈ps, 67<p ∧ e=entry p := by
  simp only [largeEntries,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨p,⟨hp,hl⟩,he⟩
    exact ⟨p,hp,hl,he.symm⟩
  · rintro ⟨p,hp,hl,he⟩
    exact ⟨p,⟨hp,hl⟩,he.symm⟩

theorem largeEntries_valid (ps : List Nat)
    (hps : ∀p∈ps, Prime p ∧ p≤1000004096) :
    ∀e∈largeEntries ps, 71≤e.value ∧ e.value≤1000004096 := by
  intro e he
  obtain ⟨p,hp,hl,rfl⟩ := (largeEntries_mem ps e).mp he
  have he := prime_eligible p (hps p hp).1 (by omega)
  rw [entry_value p he]
  have hs := prime_tier_split p (hps p hp).1 (by omega)
  exact ⟨by omega,(hps p hp).2⟩

theorem emittedHits_products (cfg : Config) (ps : List Nat) (base x : Nat)
    (hps : ∀p∈ps, Prime p ∧ p≤1000004096)
    (hcut : cfg.ppriv≤cfg.pcut) (hbase : 30*base≤1000000020000000000)
    (hsplit : ∀e∈largeEntries ps, base≤cfg.splitByte e.value ∧
      cfg.splitByte e.value≤endByte base ∧ 30*cfg.splitByte e.value≤1000000020000000000)
    (hschedule : ValidSchedule cfg ps base) (hover : (bucketResult cfg).overflow=false) :
    x∈(emittedHits cfg ps base).map decodeHit ↔
    ∃p∈ps, 71≤p ∧ ProductIn base (endByte base) p x := by
  have hv := largeEntries_valid ps hps
  have hA : x∈((privateEntries cfg ps).flatMap (fun e => tier1aProgram e base)).map decodeHit ↔
      ∃e∈largeEntries ps, e.value≤cfg.ppriv ∧ ProductIn base (endByte base) e.value x := by
    simp only [List.map_flatMap,List.mem_flatMap]
    constructor
    · rintro ⟨e,he,hx⟩
      have hm := List.mem_filter.mp he
      exact ⟨e,hm.1,of_decide_eq_true hm.2,
        (tier1aProgram_complete e base x (hv e hm.1).1 (hv e hm.1).2 hbase).mp hx⟩
    · rintro ⟨e,he,hcut,hx⟩
      exact ⟨e,List.mem_filter.mpr ⟨he,decide_eq_true hcut⟩,
        (tier1aProgram_complete e base x (hv e he).1 (hv e he).2 hbase).mpr hx⟩
  have hB : x∈((atomicEntries cfg ps).flatMap (fun e => tier1bProgram e base)).map decodeHit ↔
      ∃e∈largeEntries ps, cfg.ppriv<e.value ∧ e.value≤cfg.pcut ∧ ProductIn base (endByte base) e.value x := by
    simp only [List.map_flatMap,List.mem_flatMap]
    constructor
    · rintro ⟨e,he,hx⟩
      have hm := List.mem_filter.mp he
      have hc : cfg.ppriv<e.value ∧ e.value≤cfg.pcut := of_decide_eq_true hm.2
      exact ⟨e,hm.1,hc.1,hc.2,
        (tier1bProgram_complete e base x (hv e hm.1).1 (hv e hm.1).2 hbase).mp hx⟩
    · rintro ⟨e,he,hc1,hc2,hx⟩
      exact ⟨e,List.mem_filter.mpr ⟨he,decide_eq_true ⟨hc1,hc2⟩⟩,
        (tier1bProgram_complete e base x (hv e he).1 (hv e he).2 hbase).mpr hx⟩
  have hperm : (bucketResult cfg).written.Perm (bucketPrograms cfg ps base).flatten :=
    (buffer_pipeline_exact cfg.bufferCap cfg.bucketCap cfg.rounds cfg.reservationOrder hschedule.2 hover).trans
      hschedule.1.conserves
  have hC : x∈(bucketResult cfg).written.map decodeHit ↔
      ∃e∈largeEntries ps, cfg.pcut<e.value ∧ ProductIn base (endByte base) e.value x := by
    rw [(hperm.map decodeHit).mem_iff]
    change x∈((bucketEntries cfg ps).flatMap (fun e => tier3Program cfg e base)).map decodeHit ↔ _
    simp only [List.map_flatMap,List.mem_flatMap]
    constructor
    · rintro ⟨e,he,hx⟩
      have hm := List.mem_filter.mp he
      exact ⟨e,hm.1,of_decide_eq_true hm.2,
        (tier3Program_complete cfg e base x (hv e hm.1).1 (hv e hm.1).2 hbase (hsplit e hm.1)).mp hx⟩
    · rintro ⟨e,he,hc,hx⟩
      exact ⟨e,List.mem_filter.mpr ⟨he,decide_eq_true hc⟩,
        (tier3Program_complete cfg e base x (hv e he).1 (hv e he).2 hbase (hsplit e he)).mpr hx⟩
  have hUnion : x∈(emittedHits cfg ps base).map decodeHit ↔
      ∃e∈largeEntries ps, ProductIn base (endByte base) e.value x := by
    simp only [emittedHits,directHits,List.map_append,List.mem_append,hA,hB,hC]
    constructor
    · intro hh
      rcases hh with (⟨e,he,_,hx⟩|⟨e,he,_,_,hx⟩)|⟨e,he,_,hx⟩ <;> exact ⟨e,he,hx⟩
    · rintro ⟨e,he,hx⟩
      by_cases ha : e.value≤cfg.ppriv
      · exact Or.inl (Or.inl ⟨e,he,ha,hx⟩)
      · by_cases hb : e.value≤cfg.pcut
        · exact Or.inl (Or.inr ⟨e,he,by omega,hb,hx⟩)
        · exact Or.inr ⟨e,he,by omega,hx⟩
  rw [hUnion]
  constructor
  · rintro ⟨e,he,hx⟩
    obtain ⟨p,hp,hl,rfl⟩ := (largeEntries_mem ps e).mp he
    have he := prime_eligible p (hps p hp).1 (by omega)
    rw [entry_value p he] at hx
    have ht := prime_tier_split p (hps p hp).1 (by omega)
    exact ⟨p,hp,by omega,hx⟩
  · rintro ⟨p,hp,hl,hx⟩
    have he := prime_eligible p (hps p hp).1 (by omega)
    refine ⟨entry p,(largeEntries_mem ps _).mpr ⟨p,hp,by omega,rfl⟩,?_⟩
    simpa only [entry_value p he] using hx

def candidate (base h : Nat) : Nat := 30*(base+h/8)+residue (h%8)

theorem candidate_bounds (base h : Nat) (hh : h<524288) :
    30*base<candidate base h ∧ candidate base h<30*endByte base := by
  have hr : ∀ w : Fin 8, 0<residue w.val ∧ residue w.val<30 := by decide
  have hb : 0<residue (h%8) ∧ residue (h%8)<30 := hr ⟨h%8,Nat.mod_lt _ (by decide)⟩
  unfold candidate endByte
  omega

theorem candidate_eligible (base h : Nat) : Eligible (candidate base h) := by
  have hr : residue (h%8)<30 := (wheel_finite ⟨h%8,Nat.mod_lt _ (by decide)⟩ ⟨0,by decide⟩).1
  have hm : candidate base h%30=residue (h%8) := by unfold candidate;omega
  unfold Eligible
  rw [hm,residue_roundtrip ⟨h%8,Nat.mod_lt _ (by decide)⟩]
  exact Nat.mod_lt _ (by decide)

theorem candidate_decode (base h : Nat) : candidate base h=decodeHit (h+8*base) := by
  have hm : (h+8*base)%8=h%8 := by omega
  unfold candidate decodeHit
  rw [hm]
  omega

theorem relative_trace_mem (trace : List Nat) (base h : Nat)
    (hl : ∀j∈trace, 8*base≤j) :
    h∈trace.map (fun j => j-8*base) ↔ candidate base h∈trace.map decodeHit := by
  rw [candidate_decode]
  constructor
  · intro hm
    obtain ⟨j,hj,he⟩ := List.mem_map.mp hm
    have hjl := hl j hj
    have hh : j=h+8*base := by omega
    exact List.mem_map.mpr ⟨j,hj,by rw [hh]⟩
  · intro hm
    obtain ⟨j,hj,he⟩ := List.mem_map.mp hm
    have hh := decodeHit_injective he
    exact List.mem_map.mpr ⟨j,hj,by omega⟩

theorem markedMemory_exact (cfg : Config) (ps : List Nat) (base h : Nat)
    (hps : ∀p∈ps, Prime p ∧ p≤1000004096)
    (hcut : cfg.ppriv≤cfg.pcut) (hbase : 30*base≤1000000020000000000)
    (hsplit : ∀e∈largeEntries ps, base≤cfg.splitByte e.value ∧
      cfg.splitByte e.value≤endByte base ∧ 30*cfg.splitByte e.value≤1000000020000000000)
    (hschedule : ValidSchedule cfg ps base) (hover : (bucketResult cfg).overflow=false) :
    Gilbreath.SieveMemory.readHit (markedMemory cfg ps base) h=true ↔
    (∃p, Prime p ∧ 7≤p ∧ p≤67 ∧ p∣candidate base h) ∨
    (∃p∈ps, 71≤p ∧ ProductIn base (endByte base) p (candidate base h)) := by
  have hlow : ∀j∈emittedHits cfg ps base, 8*base≤j := by
    intro j hj
    obtain ⟨p,hp,hp71,q,hq,hprod,hL,hp2,hH⟩ :=
      (emittedHits_products cfg ps base (decodeHit j) hps hcut hbase hsplit hschedule hover).mp
        (List.mem_map.mpr ⟨j,hj,rfl⟩)
    have ht := (decodeHit_threshold j base).mpr hL
    omega
  unfold markedMemory
  rw [Gilbreath.SieveMemory.writeHits_exact,Bool.or_eq_true,Gilbreath.SieveMemory.initialMemory_exact,
    decide_eq_true_eq,relative_trace_mem _ base h hlow,
    emittedHits_products cfg ps base (candidate base h) hps hcut hbase hsplit hschedule hover]
  rfl

theorem markedMemory_prime (cfg : Config) (ps : List Nat) (base limit cover h : Nat)
    (hpsEq : ps=primesBelow cover) (hcoverMax : cover≤1000004097)
    (hcoverage : min limit (30*endByte base)≤cover*cover)
    (hcut : cfg.ppriv≤cfg.pcut) (hbase : 30*base≤1000000020000000000)
    (hstart : 65536≤base) (hh : h<524288) (hlim : candidate base h<limit)
    (hsplit : ∀e∈largeEntries ps, base≤cfg.splitByte e.value ∧
      cfg.splitByte e.value≤endByte base ∧ 30*cfg.splitByte e.value≤1000000020000000000)
    (hschedule : ValidSchedule cfg ps base) (hover : (bucketResult cfg).overflow=false) :
    Gilbreath.SieveMemory.readHit (markedMemory cfg ps base) h=false ↔ Prime (candidate base h) := by
  have hps : ∀p∈ps, Prime p ∧ p≤1000004096 := by
    intro p hp
    rw [hpsEq] at hp
    have hm := (mem_primesBelow cover p).mp hp
    exact ⟨hm.2,by omega⟩
  have hmark := markedMemory_exact cfg ps base h hps hcut hbase hsplit hschedule hover
  have hb := candidate_bounds base h hh
  have hn : 7≤candidate base h := by omega
  have hel := candidate_eligible base h
  constructor
  · intro hz
    by_cases hp : Prime (candidate base h)
    · exact hp
    · obtain ⟨p,q,hp,hp7,hep,heq,hprod,hp2⟩ := wheel_composite_factor _ hn hel hp
      have ht := prime_tier_split p hp hp7
      have hm : Gilbreath.SieveMemory.readHit (markedMemory cfg ps base) h=true := by
        apply hmark.mpr
        rcases ht with ht|ht
        · exact Or.inl ⟨p,hp,hp7,ht,⟨q,hprod⟩⟩
        · have hpc : p<cover := by
            by_cases hc : p<cover
            · exact hc
            · have hs := Nat.mul_le_mul (by omega : cover≤p) (by omega : cover≤p)
              omega
          have hmem : p∈ps := by rw [hpsEq];exact (mem_primesBelow cover p).mpr ⟨hpc,hp⟩
          exact Or.inr ⟨p,hmem,ht,q,heq,hprod,by omega,hp2,hb.2⟩
      rw [hz] at hm
      contradiction
  · intro hp
    cases hz : Gilbreath.SieveMemory.readHit (markedMemory cfg ps base) h
    · rfl
    · rcases hmark.mp hz with ⟨p,hpp,hp7,hp67,hd⟩|⟨p,hmem,hp71,q,hq,hprod,hL,hp2,hH⟩
      · have he := (prime_iff_divisors _).mp hp |>.2 p hd
        omega
      · have hpp := (hps p hmem).1
        exact False.elim ((prime_iff_no_small_prime_factor _ (by omega)).mp hp p hpp hp2 ⟨q,hprod⟩)

theorem clipThreads_false (tids : List Nat) (base limit h : Nat) (mem : Gilbreath.SieveMemory.Memory) :
    Gilbreath.SieveMemory.readHit
      (tids.foldl (fun m tid => Gilbreath.SieveMemory.threadClip base limit tid m) mem) h=false ↔
    Gilbreath.SieveMemory.readHit mem h=false ∧
      (h/2048∈tids → candidate base h<limit) := by
  induction tids generalizing mem with
  | nil => simp
  | cons tid tids ih =>
    rw [List.foldl_cons,ih,Gilbreath.SieveMemory.threadClip_exact]
    by_cases ht : h/2048=tid
    · by_cases hl : limit≤candidate base h <;>
        simp only [candidate] at hl <;>
        simp [ht,hl,List.mem_cons,candidate] <;> omega
    · simp [ht,List.mem_cons,candidate]

theorem clippedMemory_false (cfg : Config) (ps : List Nat) (base limit h : Nat) (hh : h<524288) :
    Gilbreath.SieveMemory.readHit (clippedMemory cfg ps base limit) h=false ↔
    Gilbreath.SieveMemory.readHit (markedMemory cfg ps base) h=false ∧ candidate base h<limit := by
  rw [clippedMemory,clipThreads_false]
  have hm : h/2048∈List.range 256 := List.mem_range.mpr (by omega)
  simp only [hm,true_implies]

/-- Prime semantics of the actual initialized, marked and hard-limit-clipped padded memory. -/
theorem clippedMemory_prime (cfg : Config) (ps : List Nat) (base limit cover h : Nat)
    (hpsEq : ps=primesBelow cover) (hcoverMax : cover≤1000004097)
    (hcoverage : min limit (30*endByte base)≤cover*cover)
    (hcut : cfg.ppriv≤cfg.pcut) (hbase : 30*base≤1000000020000000000)
    (hstart : 65536≤base) (hh : h<524288)
    (hsplit : ∀e∈largeEntries ps, base≤cfg.splitByte e.value ∧
      cfg.splitByte e.value≤endByte base ∧ 30*cfg.splitByte e.value≤1000000020000000000)
    (hschedule : ValidSchedule cfg ps base) (hover : (bucketResult cfg).overflow=false) :
    Gilbreath.SieveMemory.readHit (clippedMemory cfg ps base limit) h=false ↔
      Prime (candidate base h) ∧ candidate base h<limit := by
  rw [clippedMemory_false cfg ps base limit h hh]
  constructor
  · rintro ⟨hm,hl⟩
    exact ⟨(markedMemory_prime cfg ps base limit cover h hpsEq hcoverMax hcoverage hcut hbase hstart hh hl hsplit hschedule hover).mp hm,hl⟩
  · rintro ⟨hp,hl⟩
    exact ⟨(markedMemory_prime cfg ps base limit cover h hpsEq hcoverMax hcoverage hcut hbase hstart hh hl hsplit hschedule hover).mpr hp,hl⟩

theorem flatten_std (chunks : List (List Nat)) : Gilbreath.Extraction.flatten chunks=chunks.flatten := by
  induction chunks with
  | nil => rfl
  | cons xs rest ih => simp [Gilbreath.Extraction.flatten,ih]

theorem sourceSegment_mem (ps : List Nat) (base limit x : Nat) (cfg : Config) :
    x∈sourceSegment ps base limit cfg ↔
    ∃tid, tid<256 ∧ ∃word, word<64 ∧ ∃bit, bit<32 ∧
      (clippedMemory cfg ps base limit (65*tid+word)).getLsbD bit=false ∧
      x=Gilbreath.Extraction.wordInteger (30*base+7680*tid+120*word) bit := by
  unfold sourceSegment
  rw [flatten_std]
  simp only [Gilbreath.Extraction.sourceSegmentLists,←List.flatMap_def,List.mem_flatMap,List.mem_range,
    Gilbreath.Extraction.threadPrimes,List.mem_flatMap,List.mem_range,Gilbreath.Extraction.wordPrimes_mem]

theorem extraction_location (tid word bit : Nat) (ht : tid<256) (hw : word<64) (hb : bit<32) :
    let h := 2048*tid+32*word+bit
    h<524288 ∧ hitWord h=65*tid+word ∧ h%32=bit := by
  dsimp only
  unfold hitWord
  omega

theorem extraction_candidate (base tid word bit : Nat) (hb : bit<32) :
    candidate base (2048*tid+32*word+bit)=
      Gilbreath.Extraction.wordInteger (30*base+7680*tid+120*word) bit := by
  have hm : (2048*tid+32*word+bit)%8=bit%8 := by omega
  unfold candidate Gilbreath.Extraction.wordInteger
  rw [hm]
  omega

/-- Complete segment membership, derived through tier execution, successful
reservation conservation, presieve initialization, clipping and source ffs loops. -/
theorem sourceSegment_mem_prime (cfg : Config) (ps : List Nat) (base limit cover x : Nat)
    (hpsEq : ps=primesBelow cover) (hcoverMax : cover≤1000004097)
    (hcoverage : min limit (30*endByte base)≤cover*cover)
    (hcut : cfg.ppriv≤cfg.pcut) (hbase : 30*base≤1000000020000000000)
    (hstart : 65536≤base)
    (hsplit : ∀e∈largeEntries ps, base≤cfg.splitByte e.value ∧
      cfg.splitByte e.value≤endByte base ∧ 30*cfg.splitByte e.value≤1000000020000000000)
    (hschedule : ValidSchedule cfg ps base) (hover : (bucketResult cfg).overflow=false) :
    x∈sourceSegment ps base limit cfg ↔
      30*base≤x ∧ x<min limit (30*endByte base) ∧ Prime x := by
  rw [sourceSegment_mem]
  constructor
  · rintro ⟨tid,ht,word,hw,bit,hb,hzero,hx⟩
    let h := 2048*tid+32*word+bit
    have hloc := extraction_location tid word bit ht hw hb
    have hz : Gilbreath.SieveMemory.readHit (clippedMemory cfg ps base limit) h=false := by
      unfold Gilbreath.SieveMemory.readHit
      rw [hloc.2.1,hloc.2.2]
      exact hzero
    have hm := (clippedMemory_prime cfg ps base limit cover h hpsEq hcoverMax hcoverage hcut hbase hstart hloc.1 hsplit hschedule hover).mp hz
    have he : candidate base h=x := by
      dsimp only [h]
      rw [extraction_candidate base tid word bit hb]
      exact hx.symm
    have hbd := candidate_bounds base h hloc.1
    rw [he] at hm hbd
    exact ⟨by omega,by omega,hm.1⟩
  · rintro ⟨hL,hH,hprime⟩
    have hel := prime_eligible x hprime (by omega)
    have hb : toBit (x%30)<8 := hel
    let h := 8*(x/30-base)+toBit (x%30)
    have hh : h<524288 := by dsimp only [h];unfold endByte at hH;omega
    have hr := inverse_residue_finite ⟨x%30,Nat.mod_lt _ (by decide)⟩ hb
    change residue (toBit (x%30))=x%30 at hr
    have he : candidate base h=x := by
      have hd : h/8=x/30-base := by dsimp only [h];omega
      have hm : h%8=toBit (x%30) := by dsimp only [h];omega
      unfold candidate
      rw [hd,hm,hr]
      omega
    have hz : Gilbreath.SieveMemory.readHit (clippedMemory cfg ps base limit) h=false :=
      (clippedMemory_prime cfg ps base limit cover h hpsEq hcoverMax hcoverage hcut hbase hstart hh hsplit hschedule hover).mpr
        ⟨by rw [he];exact hprime,by rw [he];omega⟩
    let tid := h/2048
    let word := (h%2048)/32
    let bit := h%32
    have ht : tid<256 := by dsimp only [tid];omega
    have hw : word<64 := by dsimp only [word];omega
    have hbit : bit<32 := by dsimp only [bit];omega
    have hrepr : 2048*tid+32*word+bit=h := by dsimp only [tid,word,bit];omega
    have hloc := extraction_location tid word bit ht hw hbit
    refine ⟨tid,ht,word,hw,bit,hbit,?_,?_⟩
    · unfold Gilbreath.SieveMemory.readHit at hz
      rw [←hrepr,hloc.2.1,hloc.2.2] at hz
      exact hz
    · rw [←extraction_candidate base tid word bit hbit,hrepr,he]

theorem primeInterval_ordered (L H : Nat) : (Gilbreath.HostCoverage.primeInterval L H).Pairwise (·<·) := by
  apply List.Pairwise.filter
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  simp only [List.getElem_range']
  omega

/-- Exact list equality for the source-shaped segment pipeline. `ValidSchedule`
exposes the remaining CUDA control-flow/linearization refinement; no bitmap,
prime-output or no-lost-hit equality is a premise. -/
theorem sourceSegment_eq_primeInterval (cfg : Config) (ps : List Nat) (base limit cover : Nat)
    (hpsEq : ps=primesBelow cover) (hcoverMax : cover≤1000004097)
    (hcoverage : min limit (30*endByte base)≤cover*cover)
    (hcut : cfg.ppriv≤cfg.pcut) (hbase : 30*base≤1000000020000000000)
    (hstart : 65536≤base)
    (hsplit : ∀e∈largeEntries ps, base≤cfg.splitByte e.value ∧
      cfg.splitByte e.value≤endByte base ∧ 30*cfg.splitByte e.value≤1000000020000000000)
    (hschedule : ValidSchedule cfg ps base) (hover : (bucketResult cfg).overflow=false) :
    sourceSegment ps base limit cfg=
      Gilbreath.HostCoverage.primeInterval (30*base) (min limit (30*(base+65536))) := by
  have ha : (sourceSegment ps base limit cfg).Pairwise (·<·) :=
    Gilbreath.Extraction.sourceSegmentLists_ordered (30*base)
      (fun tid word => clippedMemory cfg ps base limit (65*tid+word))
  have hb := primeInterval_ordered (30*base) (min limit (30*endByte base))
  have haN : (sourceSegment ps base limit cfg).Nodup := ha.imp (by intro a b hab;omega)
  have hbN : (Gilbreath.HostCoverage.primeInterval (30*base) (min limit (30*endByte base))).Nodup := hb.imp (by intro a b hab;omega)
  have hp := (List.perm_ext_iff_of_nodup haN hbN).mpr (by
    intro x
    rw [sourceSegment_mem_prime cfg ps base limit cover x hpsEq hcoverMax hcoverage hcut hbase hstart hsplit hschedule hover,
      Gilbreath.HostCoverage.primeInterval_mem])
  exact hp.eq_of_pairwise (by intro a b _ _ hab hba;omega) ha hb

/-- Barrier/threshold requirements of the production configuration. The
operational list theorem is stronger arithmetically, but actual CUDA refinement
must retain the nonempty Tier1a synchronization and ordered host cuts. -/
def ProductionGeometry (cfg : Config) (base limit cover : Nat) : Prop :=
  71≤cfg.ppriv ∧ cfg.ppriv≤cfg.pcut ∧ cfg.pcut≤cfg.pmed ∧
  65536≤base ∧ 30*base<limit ∧ 30*endByte base≤1000000020000000000 ∧
  cover≤1000004097 ∧ min limit (30*endByte base)≤cover*cover

/-- Production-geometry form of the exact segment result. -/
theorem sourceSegment_production (cfg : Config) (ps : List Nat) (base limit cover : Nat)
    (hps : ps=primesBelow cover) (hg : ProductionGeometry cfg base limit cover)
    (hsplit : ∀e∈largeEntries ps, base≤cfg.splitByte e.value ∧ cfg.splitByte e.value≤endByte base)
    (hschedule : ValidSchedule cfg ps base) (hover : (bucketResult cfg).overflow=false) :
    sourceSegment ps base limit cfg=
      Gilbreath.HostCoverage.primeInterval (30*base) (min limit (30*(base+65536))) := by
  rcases hg with ⟨hpriv,hcut,hmed,hstart,hlimit,hend,hcover,hcoverage⟩
  apply sourceSegment_eq_primeInterval cfg ps base limit cover hps hcover hcoverage hcut
    (by unfold endByte at hend;omega) hstart
  · intro e he
    have hs := hsplit e he
    exact ⟨hs.1,hs.2,by omega⟩
  · exact hschedule
  · exact hover

theorem production_tier1a_nonempty (cfg : Config) (ps : List Nat) (base limit cover : Nat)
    (hps : ps=primesBelow cover) (hg : ProductionGeometry cfg base limit cover) :
    ∃e∈privateEntries cfg ps, e.value=71 := by
  rcases hg with ⟨hpriv,hcut,hmed,hstart,hlimit,hend,hcoverMax,hcoverage⟩
  have hcover : 71<cover := by
    by_cases hc : 71<cover
    · exact hc
    · have hs := Nat.mul_le_mul (by omega : cover≤71) (by omega : cover≤71)
      unfold endByte at hcoverage
      omega
  have hmem : 71∈ps := by
    rw [hps]
    exact (mem_primesBelow cover 71).mpr ⟨hcover,by decide⟩
  have he : Eligible 71 := by unfold Eligible;decide
  refine ⟨entry 71,List.mem_filter.mpr ⟨?_,?_⟩,entry_value 71 he⟩
  · exact (largeEntries_mem ps _).mpr ⟨71,hmem,by decide,rfl⟩
  · exact decide_eq_true (by rw [entry_value 71 he];exact hpriv)

theorem interleaves_empty_prefix {queues : List (List α)} {events : List α}
    (h : Interleaves queues events) : Interleaves ([]::queues) events := by
  induction h with
  | done n => simpa only [List.replicate_succ] using (Interleaves.done (α:=α) (n+1))
  | step before after a tail rest h ih =>
    exact Interleaves.step ([]::before) after a tail rest ih

theorem interleaves_first_queue (first : List α) (rest : List (List α)) (events : List α)
    (h : Interleaves ([]::rest) events) : Interleaves (first::rest) (first++events) := by
  induction first with
  | nil => exact h
  | cons a t ih => exact Interleaves.step [] rest a t (t++events) ih

theorem serial_interleaving (queues : List (List α)) : Interleaves queues queues.flatten := by
  induction queues with
  | nil => exact Interleaves.done 0
  | cons first rest ih =>
    exact interleaves_first_queue first rest rest.flatten (interleaves_empty_prefix ih)

/-- A concrete legal scheduling configuration exists; successful capacities
can be chosen by the already-proved source retry procedure. -/
def serialConfig (cfg : Config) (ps : List Nat) (base : Nat) : Config :=
  let programs := bucketPrograms cfg ps base
  {cfg with rounds:=programs, reservationOrder:=(programs.map (roundBatches cfg.bufferCap)).flatten}

theorem serialConfig_valid (cfg : Config) (ps : List Nat) (base : Nat) :
    ValidSchedule (serialConfig cfg ps base) ps base := by
  constructor
  · exact serial_interleaving (bucketPrograms cfg ps base)
  · exact serial_interleaving ((bucketPrograms cfg ps base).map (roundBatches cfg.bufferCap))

/-- The root's executable two-stage CPU base sieve supplies the exact input
list used by the assembled GPU segment theorem. -/
theorem generated_sourceSegment_production (cfg : Config) (root baseLimit base limit : Nat)
    (hroot : baseLimit<(root+1)*(root+1))
    (hg : ProductionGeometry cfg base limit (baseLimit+1))
    (hsplit : ∀e∈largeEntries (Gilbreath.BaseSieve.generate root baseLimit),
      base≤cfg.splitByte e.value ∧ cfg.splitByte e.value≤endByte base)
    (hschedule : ValidSchedule cfg (Gilbreath.BaseSieve.generate root baseLimit) base)
    (hover : (bucketResult cfg).overflow=false) :
    sourceSegment (Gilbreath.BaseSieve.generate root baseLimit) base limit cfg=
      Gilbreath.HostCoverage.primeInterval (30*base) (min limit (30*(base+65536))) := by
  exact sourceSegment_production cfg _ base limit (baseLimit+1)
    (Gilbreath.BaseSieve.generate_eq_primesBelow root baseLimit hroot) hg hsplit hschedule hover

end Gilbreath.GpuSieveExecution
