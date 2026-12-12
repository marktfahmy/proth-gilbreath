import Gilbreath.Phase1Sieve
import Gilbreath.Problem

namespace Gilbreath.Presieve
open Gilbreath.Wheel Gilbreath.Phase1

/-- Host inner loop accumulates the eight bit masks for one prime. -/
def primeMask (p byte : Nat) : Nat → BitVec 8
  | 0 => 0
  | count+1 =>
    let old:=primeMask p byte count
    if (30*byte+residue count)%p=0 then old ||| BitVec.twoPow 8 count else old

theorem primeMask_bit (p byte count bit : Nat) (hc:count≤8) (hb:bit<8) :
    (primeMask p byte count).getLsbD bit=true ↔
      bit<count ∧ p ∣ 30*byte+residue bit := by
  induction count with
  | zero => simp [primeMask]
  | succ count ih =>
    simp only [primeMask]
    split
    · rename_i hd
      rw [BitVec.getLsbD_or,Bool.or_eq_true,ih (by omega),BitVec.getLsbD_twoPow]
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      constructor
      · rintro (⟨hl,hdiv⟩ | ⟨_,he⟩)
        · exact ⟨by omega,hdiv⟩
        · subst bit; exact ⟨by omega,Nat.dvd_of_mod_eq_zero hd⟩
      · rintro ⟨hl,hdiv⟩
        by_cases he:count=bit
        · exact Or.inr ⟨by omega,he⟩
        · exact Or.inl ⟨by omega,hdiv⟩
    · rename_i hd
      rw [ih (by omega)]
      constructor
      · rintro ⟨hl,hdiv⟩; exact ⟨by omega,hdiv⟩
      · rintro ⟨hl,hdiv⟩
        have he:bit≠count := by
          intro he; subst bit; exact hd (Nat.mod_eq_zero_of_dvd hdiv)
        exact ⟨by omega,hdiv⟩

def groupMask (byte : Nat) : List Nat → BitVec 8
  | [] => 0
  | p::ps => primeMask p byte 8 ||| groupMask byte ps

theorem groupMask_bit (byte bit : Nat) (ps : List Nat) (hb:bit<8) :
    (groupMask byte ps).getLsbD bit=true ↔ ∃p∈ps, p ∣ 30*byte+residue bit := by
  induction ps with
  | nil => simp [groupMask]
  | cons p ps ih =>
    simp only [groupMask,BitVec.getLsbD_or,Bool.or_eq_true,primeMask_bit p byte 8 bit (by decide) hb,ih]
    simp [hb]

theorem periods_valid : ∀g:Fin 7, 4≤presievePeriod g.val ∧
    ∀p∈presieveGroup g.val, p ∣ presievePeriod g.val := by decide

/-- Source's four copied wrap bytes, accessed only through P+3. -/
def tableByte (g idx : Nat) : BitVec 8 :=
  let P:=presievePeriod g
  groupMask (if idx<P then idx else idx-P) (presieveGroup g)

theorem tableByte_bit (g:Fin 7) (idx bit:Nat) (hi:idx<presievePeriod g.val+4) (hb:bit<8) :
    (tableByte g.val idx).getLsbD bit=true ↔
      ∃p∈presieveGroup g.val, p ∣ 30*idx+residue bit := by
  have hP:=(periods_valid g).1
  have he:(if idx<presievePeriod g.val then idx else idx-presievePeriod g.val)=
      idx%presievePeriod g.val := by
    split
    · exact (Nat.mod_eq_of_lt ‹idx<presievePeriod g.val›).symm
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  unfold tableByte
  dsimp only
  rw [he,groupMask_bit _ bit _ hb]
  constructor <;> rintro ⟨p,hp,hd⟩ <;> refine ⟨p,hp,?_⟩
  · exact (presieve_divisibility idx (residue bit) (presievePeriod g.val) p
      ((periods_valid g).2 p hp)).mp hd
  · exact (presieve_divisibility idx (residue bit) (presievePeriod g.val) p
      ((periods_valid g).2 p hp)).mpr hd

def positionedByte (x:BitVec 8) (j:Nat) : BitVec 32 := x.setWidth 32 <<< (8*j)

theorem positionedByte_bit (x:BitVec 8) (j k bit:Nat) (hj:j<4) (hk:k<4) (hb:bit<8) :
    (positionedByte x j).getLsbD (8*k+bit)=(decide (j=k) && x.getLsbD bit) := by
  unfold positionedByte
  rw [BitVec.getLsbD_shiftLeft,BitVec.getLsbD_setWidth]
  by_cases he:j=k
  · subst j
    simp [show 8*k+bit<32 by omega,show ¬8*k+bit<8*k by omega,
      show 8*k+bit-8*k=bit by omega,show bit<32 by omega]
  · by_cases hl:k<j
    · simp [he,show 8*k+bit<8*j by omega]
    · rw [BitVec.getLsbD_of_ge x (8*k+bit-8*j) (by omega)]
      simp [he]

/-- Host shifts/ORs four consecutive wrapped bytes into each flat32 entry. -/
def flatWord (g idx:Nat) : BitVec 32 :=
  positionedByte (tableByte g idx) 0 |||
  positionedByte (tableByte g (idx+1)) 1 |||
  positionedByte (tableByte g (idx+2)) 2 |||
  positionedByte (tableByte g (idx+3)) 3

theorem flatWord_byte (g idx k bit:Nat) (hk:k<4) (hb:bit<8) :
    (flatWord g idx).getLsbD (8*k+bit)=(tableByte g (idx+k)).getLsbD bit := by
  unfold flatWord
  simp only [BitVec.getLsbD_or,
    positionedByte_bit _ 0 k bit (by decide) hk hb,
    positionedByte_bit _ 1 k bit (by decide) hk hb,
    positionedByte_bit _ 2 k bit (by decide) hk hb,
    positionedByte_bit _ 3 k bit (by decide) hk hb]
  have h:k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
  rcases h with rfl|rfl|rfl|rfl <;> simp

theorem flatWord_bit (g:Fin 7) (idx k bit:Nat) (hi:idx<presievePeriod g.val)
    (hk:k<4) (hb:bit<8) :
    (flatWord g.val idx).getLsbD (8*k+bit)=true ↔
      ∃p∈presieveGroup g.val, p ∣ 30*(idx+k)+residue bit := by
  rw [flatWord_byte g.val idx k bit hk hb]
  exact tableByte_bit g (idx+k) bit (by omega) hb

def advanceOffset (P o:Nat) : Nat := if o+4≥P then o+4-P else o+4

def offsetRun (P:Nat) : Nat → Nat → Nat
  | 0,o=>o
  | steps+1,o=>offsetRun P steps (advanceOffset P o)

theorem offsetRun_exact (P steps o:Nat) (hP:4≤P) (ho:o<P) :
    offsetRun P steps o=(o+4*steps)%P := by
  induction steps generalizing o with
  | zero => simp [offsetRun,Nat.mod_eq_of_lt ho]
  | succ steps ih =>
    have ha:advanceOffset P o=(o+4)%P := presieve_advance o P hP ho
    rw [offsetRun,ih _ (by rw [ha]; exact Nat.mod_lt _ (by omega)),ha]
    rw [Nat.mod_add_mod]
    congr 1
    omega

/-- A GPU thread's cyclic table lookup has the same divisibility bits as its
    absolute byte address, including windows that cross a period boundary. -/
theorem device_lookup_exact (g:Fin 7) (base tid word k bit:Nat)
    (hk:k<4) (hb:bit<8) :
    (flatWord g.val (offsetRun (presievePeriod g.val) word
      ((base%presievePeriod g.val+256*tid)%presievePeriod g.val))).getLsbD (8*k+bit)=true ↔
      ∃p∈presieveGroup g.val, p ∣ 30*(base+256*tid+4*word+k)+residue bit := by
  have hP:=(periods_valid g).1
  rw [offsetRun_exact _ _ _ hP (Nat.mod_lt _ (by omega)),Nat.mod_add_mod]
  have hi:((base%presievePeriod g.val+256*tid+4*word)%presievePeriod g.val)<
      presievePeriod g.val := Nat.mod_lt _ (by omega)
  rw [flatWord_bit g _ k bit hi hk hb]
  constructor <;> rintro ⟨p,hp,hd⟩ <;> refine ⟨p,hp,?_⟩
  all_goals
    have hdvd: p∣presievePeriod g.val := (periods_valid g).2 p hp
    simp only [Nat.dvd_iff_mod_eq_zero] at hd ⊢
    simp [Nat.add_mod,Nat.mul_mod,Nat.mod_mod_of_dvd _ hdvd] at hd ⊢
    exact hd

def deviceWord (base tid word:Nat) (g:Fin 7) : BitVec 32 :=
  flatWord g.val (offsetRun (presievePeriod g.val) word
    ((base%presievePeriod g.val+256*tid)%presievePeriod g.val))

def combineWords (base tid word:Nat) : List (Fin 7) → BitVec 32
  | []=>0
  | g::gs=>deviceWord base tid word g ||| combineWords base tid word gs

theorem combineWords_bit (base tid word k bit:Nat) (gs:List (Fin 7))
    (hk:k<4) (hb:bit<8) :
    (combineWords base tid word gs).getLsbD (8*k+bit)=true ↔
      ∃g∈gs, ∃p∈presieveGroup g.val, p ∣ 30*(base+256*tid+4*word+k)+residue bit := by
  induction gs with
  | nil=>simp [combineWords]
  | cons g gs ih=>
    rw [combineWords,BitVec.getLsbD_or,Bool.or_eq_true,ih]
    unfold deviceWord
    rw [device_lookup_exact g base tid word k bit hk hb]
    simp

theorem group_prime_bounds : ∀g:Fin 7, ∀p∈presieveGroup g.val, p≤67 := by decide

theorem group_prime_membership : ∀p:Fin 68,
    (∃g:Fin 7,p.val∈presieveGroup g.val) ↔
      Gilbreath.Problem.Prime p.val ∧ 7≤p.val ∧ p.val≤67 := by decide

theorem groups_exact (p:Nat) : (∃g:Fin 7,p∈presieveGroup g.val) ↔
    Gilbreath.Problem.Prime p ∧ 7≤p ∧ p≤67 := by
  by_cases hp:p≤67
  · exact group_prime_membership ⟨p,by omega⟩
  · constructor
    · rintro ⟨g,hg⟩; have hh:=group_prime_bounds g p hg; omega
    · rintro ⟨_,_,hh⟩; omega

/-- Exactly the seven-table OR written to each private padded data word. -/
def initializedWord (base tid word:Nat) : BitVec 32 :=
  combineWords base tid word (List.finRange 7)

theorem initializedWord_exact (base tid word k bit:Nat) (hk:k<4) (hb:bit<8) :
    (initializedWord base tid word).getLsbD (8*k+bit)=true ↔
      ∃p, Gilbreath.Problem.Prime p ∧ 7≤p ∧ p≤67 ∧
        p ∣ 30*(base+256*tid+4*word+k)+residue bit := by
  unfold initializedWord
  rw [combineWords_bit base tid word k bit _ hk hb]
  constructor
  · rintro ⟨g,_,p,hpg,hd⟩
    have hp:=(groups_exact p).mp ⟨g,hpg⟩
    exact ⟨p,hp.1,hp.2.1,hp.2.2,hd⟩
  · rintro ⟨p,hp,hl,hu,hd⟩
    obtain ⟨g,hg⟩:=(groups_exact p).mpr ⟨hp,hl,hu⟩
    exact ⟨g,by simp,p,hg,hd⟩

theorem presieve_never_marks_prime (base tid word k bit:Nat) (hbase:1966080≤30*base)
    (hk:k<4) (hb:bit<8)
    (hp:Gilbreath.Problem.Prime (30*(base+256*tid+4*word+k)+residue bit)) :
    (initializedWord base tid word).getLsbD (8*k+bit)=false := by
  cases he:(initializedWord base tid word).getLsbD (8*k+bit)
  · rfl
  · obtain ⟨p,_,hl,hu,hd⟩:=(initializedWord_exact base tid word k bit hk hb).mp he
    have hh:=(Gilbreath.Problem.prime_iff_divisors _).mp hp |>.2 p hd
    simp only [Nat.mul_add] at hh
    omega

end Gilbreath.Presieve
