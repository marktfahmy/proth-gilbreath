import Gilbreath.PresieveExecution

namespace Gilbreath.SieveMemory
open Gilbreath.Phase1 Gilbreath.Wheel

abbrev Memory := Nat → BitVec 32

def readHit (mem:Memory) (h:Nat) : Bool := (mem (hitWord h)).getLsbD (h%32)

/-- Atomic OR has its documented single-word linearized semantics. -/
def insertHit (mem:Memory) (h:Nat) : Memory :=
  fun w=>if w=hitWord h then mem w ||| BitVec.twoPow 32 (h%32) else mem w

theorem hit_location_injective (h j:Nat) (hw:hitWord h=hitWord j) (hb:h%32=j%32) : h=j := by
  unfold hitWord at hw
  omega

theorem insertHit_exact (mem:Memory) (h j:Nat) :
    readHit (insertHit mem h) j=(readHit mem j || decide (j=h)) := by
  unfold readHit insertHit
  by_cases hw:hitWord j=hitWord h
  · rw [ite_eq_left hw,BitVec.getLsbD_or,BitVec.getLsbD_twoPow]
    have he:(h%32=j%32) ↔ j=h := by
      constructor
      · intro hb; exact (hit_location_injective j h hw hb.symm)
      · intro hb; subst j; rfl
    simp [he,Nat.mod_lt h (by decide:0<32)]
  · rw [ite_eq_right hw]
    have he:j≠h := by intro he; subst j; exact hw rfl
    simp [he]

def writeHits : List Nat → Memory → Memory
  | [],mem=>mem
  | h::hs,mem=>writeHits hs (insertHit mem h)

theorem writeHits_exact (hs:List Nat) (mem:Memory) (h:Nat) :
    readHit (writeHits hs mem) h=(readHit mem h || decide (h∈hs)) := by
  induction hs generalizing mem with
  | nil=>simp [writeHits]
  | cons j js ih=>
    rw [writeHits,ih,insertHit_exact]
    simp [List.mem_cons,Bool.or_assoc]

/-- Arbitrary atomic execution orders with identical hit sets have identical
    observable candidate bits; repeated marks are harmless. -/
theorem writeHits_order_independent (as bs:List Nat) (mem:Memory)
    (he:∀h,h∈as ↔ h∈bs) :
    ∀h,readHit (writeHits as mem) h=readHit (writeHits bs mem) h := by
  intro h
  simp only [writeHits_exact,he h]

def initialMemory (base:Nat) (padding:Memory) : Memory :=
  fun w=>if w%65<64 then Gilbreath.Presieve.initializedWord base (w/65) (w%65) else padding w

theorem initialMemory_exact (base h:Nat) (padding:Memory) :
    readHit (initialMemory base padding) h=true ↔
      ∃p,Gilbreath.Problem.Prime p ∧ 7≤p ∧ p≤67 ∧
        p ∣ 30*(base+h/8)+residue (h%8) := by
  have hm:hitWord h%65<64 := by unfold hitWord; omega
  have ht:hitWord h/65=h/2048 := by unfold hitWord; omega
  have hw:hitWord h%65=(h/32)%64 := by unfold hitWord; omega
  have hb:h%32=8*((h/8)%4)+h%8 := by omega
  unfold readHit initialMemory
  rw [ite_eq_left hm,ht,hw,hb,
    Gilbreath.Presieve.initializedWord_exact base (h/2048) ((h/32)%64) ((h/8)%4) (h%8)
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]
  have he:base+256*(h/2048)+4*((h/32)%64)+(h/8)%4=base+h/8 := by omega
  rw [he]

theorem insertHit_in_bounds (h:Nat) (hh:h<524288) :
    hitWord h<16640 ∧ h%32<32 ∧ hitWord h%65<64 := by
  refine ⟨hitWord_bound h hh,Nat.mod_lt _ (by decide),?_⟩
  unfold hitWord
  omega

/-- Little-endian byte replacement in the padded word containing r. -/
def writeByte (mem:Memory) (r:Nat) (value:BitVec 8) : Memory :=
  fun w=>if w=byteWord r then
    (mem w &&& ~~~(Gilbreath.Presieve.positionedByte (BitVec.allOnes 8) (r%4))) |||
      Gilbreath.Presieve.positionedByte value (r%4)
    else mem w

theorem writeByte_exact (mem:Memory) (r h:Nat) (value:BitVec 8) :
    readHit (writeByte mem r value) h=
      if h/8=r then value.getLsbD (h%8) else readHit mem h := by
  have hh:hitWord h=byteWord (h/8) := by unfold hitWord byteWord; omega
  have hb:h%32=8*((h/8)%4)+h%8 := by omega
  unfold writeByte readHit
  dsimp only
  by_cases hw:hitWord h=byteWord r
  · rw [ite_eq_left hw,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hb]
    rw [Gilbreath.Presieve.positionedByte_bit _ (r%4) ((h/8)%4) (h%8)
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)),
      Gilbreath.Presieve.positionedByte_bit _ (r%4) ((h/8)%4) (h%8)
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)),
      BitVec.getLsbD_allOnes]
    have hword:(h/8)/4=r/4 := byteWord_injective_words (h/8) r (by rw [←hh]; exact hw)
    by_cases he:h/8=r
    · have hm:r%4=(h/8)%4 := by omega
      simp [he,hm,Nat.mod_lt h (by decide:0<8)]
    · have hm:r%4≠(h/8)%4 := by omega
      simp [he,hm,show 8*((h/8)%4)+h%8<32 by omega]
  · rw [ite_eq_right hw]
    have he:h/8≠r := by intro he; rw [hh,he] at hw; exact hw rfl
    simp [he]

theorem private_byte_owners (t u r s:Nat) (hr:r<256) (hs:s<256)
    (he:256*t+r=256*u+s) : t=u ∧ r=s := by omega

/-- The exact inner byte-clipping loop, including preservation of prior marks. -/
def clipBits (start limit:Nat) : Nat → BitVec 8 → BitVec 8
  | 0,value=>value
  | count+1,value=>
    let cur:=clipBits start limit count value
    if limit≤start+residue count then cur ||| BitVec.twoPow 8 count else cur

theorem clipBits_exact (start limit count bit:Nat) (hc:count≤8) (hb:bit<8)
    (value:BitVec 8) :
    (clipBits start limit count value).getLsbD bit=
      (value.getLsbD bit || (decide (bit<count) && decide (limit≤start+residue bit))) := by
  induction count with
  | zero=>simp [clipBits]
  | succ count ih=>
    rw [clipBits]
    split
    · rename_i hm
      rw [BitVec.getLsbD_or,BitVec.getLsbD_twoPow,ih (by omega)]
      by_cases he:bit=count
      · subst bit; simp [hm,show count<8 by omega]
      · have hh:(bit<count+1)↔bit<count := by omega
        simp [hh,Ne.symm he]
    · rename_i hm
      rw [ih (by omega)]
      by_cases he:bit=count
      · subst bit; simp [hm]
      · have hh:(bit<count+1)↔bit<count := by omega
        simp [hh]

def clipByte (start limit:Nat) (value:BitVec 8) : BitVec 8 :=
  if limit≤start then BitVec.allOnes 8
  else if limit<start+30 then clipBits start limit 8 value else value

theorem clipByte_exact (start limit bit:Nat) (hb:bit<8) (value:BitVec 8) :
    (clipByte start limit value).getLsbD bit=
      (value.getLsbD bit || decide (limit≤start+residue bit)) := by
  have hr:(residue bit)<30 := by
    have hh:=(wheel_finite ⟨bit,hb⟩ ⟨0,by decide⟩).1
    exact hh
  unfold clipByte
  split
  · rename_i hl
    simp only [BitVec.getLsbD_allOnes,hb,decide_true,
      show limit≤start+residue bit by omega,Bool.or_true]
  · split
    · rw [clipBits_exact start limit 8 bit (by decide) hb]
      simp [hb]
    · rename_i hh
      simp [show ¬limit≤start+residue bit by omega]

def readByte (mem:Memory) (r:Nat) : BitVec 8 :=
  ((mem (byteWord r)) >>> (8*(r%4))).setWidth 8

theorem readByte_bit (mem:Memory) (r bit:Nat) (hb:bit<8) :
    (readByte mem r).getLsbD bit=readHit mem (8*r+bit) := by
  unfold readByte readHit
  rw [BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,
    hitWord_byte r bit hb]
  have hi:(8*r+bit)%32=bit+8*(r%4) := by omega
  simp only [hb,decide_true,Bool.true_and,hi]
  congr 1
  omega

def clipOne (base limit:Nat) (r:Nat) (mem:Memory) : Memory :=
  writeByte mem r (clipByte (30*(base+r)) limit (readByte mem r))

theorem clipOne_exact (base limit r h:Nat) (mem:Memory) :
    readHit (clipOne base limit r mem) h=
      (readHit mem h || (decide (h/8=r) && decide (limit≤30*(base+h/8)+residue (h%8)))) := by
  unfold clipOne
  rw [writeByte_exact,clipByte_exact _ _ _ (Nat.mod_lt _ (by decide)),
    readByte_bit _ _ _ (Nat.mod_lt _ (by decide))]
  by_cases he:h/8=r
  · have hh:8*r+h%8=h := by omega
    simp only [he,hh,↓reduceIte,decide_true,Bool.true_and]
  · simp only [he,↓reduceIte,decide_false,Bool.false_and,Bool.or_false]

def clipBytes (base limit:Nat) : List Nat → Memory → Memory
  | [],mem=>mem
  | r::rs,mem=>clipBytes base limit rs (clipOne base limit r mem)

theorem clipBytes_exact (base limit h:Nat) (rs:List Nat) (mem:Memory) :
    readHit (clipBytes base limit rs mem) h=
      (readHit mem h || (decide (h/8∈rs) && decide (limit≤30*(base+h/8)+residue (h%8)))) := by
  induction rs generalizing mem with
  | nil=>simp [clipBytes]
  | cons r rs ih=>
    rw [clipBytes,ih,clipOne_exact]
    by_cases he:h/8=r <;> by_cases hm:h/8∈rs <;>
      cases hc:decide (limit≤30*(base+h/8)+residue (h%8)) <;>
      simp [he,hm,List.mem_cons]

def threadClip (base limit tid:Nat) (mem:Memory) : Memory :=
  if limit<30*(base+256*tid)+7680 then
    clipBytes base limit ((List.range 256).map (fun r=>256*tid+r)) mem
  else mem

theorem threadClip_exact (base limit tid h:Nat) (mem:Memory) :
    readHit (threadClip base limit tid mem) h=
      (readHit mem h || (decide (h/2048=tid) && decide (limit≤30*(base+h/8)+residue (h%8)))) := by
  have hr:residue (h%8)<30 := (wheel_finite ⟨h%8,Nat.mod_lt _ (by decide)⟩ ⟨0,by decide⟩).1
  have hm:(h/8∈((List.range 256).map (fun r=>256*tid+r))) ↔ h/2048=tid := by
    simp only [List.mem_map,List.mem_range]
    constructor
    · rintro ⟨r,hr,he⟩; omega
    · intro he; exact ⟨(h/8)%256,by omega,by omega⟩
  unfold threadClip
  split
  · rw [clipBytes_exact]
    simp only [hm]
  · rename_i hc
    by_cases ht:h/2048=tid
    · have hh:¬limit≤30*(base+h/8)+residue (h%8) := by omega
      simp [hh]
    · simp [ht]

end Gilbreath.SieveMemory
