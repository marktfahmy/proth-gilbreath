import Gilbreath.PrimeFactors

namespace Gilbreath.InitialGapBounds
open Gilbreath.Problem

def H : Nat := 3932160

def anchors : List Nat :=
  [65537,131101,196613,262147,327689,393241,458789,524309,589829,655373,
   720899,786433,851971,917513,983063,1048583,1114117,1179649,1245187,1310723,
   1376257,1441807,1507369,1572869,1638431,1703941,1769473,1835017,1900553,1966123,
   2031671,2097169,2162717,2228243,2293771,2359303,2424833,2490377,2555911,2621447,
   2686979,2752513,2818103,2883593,2949137,3014659,3080237,3145739,3211279,3276803,
   3342341,3407881,3473419,3538949,3604481,3670027,3735553,3801097,3866627]

/-- Trial division only through1983; this checks fewer than2000 divisors per anchor. -/
def trialCheck (n : Nat) : Bool :=
  (List.range' 2 1982).all (fun d => decide (n%d≠0))

theorem trialCheck_sound (n : Nat) (hn : 2≤n) (hb : n<1984*1984)
    (ht : trialCheck n=true) : Prime n := by
  by_cases hp : Prime n
  · exact hp
  · obtain ⟨p,hp,hd,hs⟩ := composite_small_prime_factor n hn hp
    have h2 := hp.1
    have hlt : p<1984 := by
      by_cases h : p<1984
      · exact h
      · have hm := Nat.mul_le_mul (show 1984≤p by omega) (show 1984≤p by omega)
        omega
    have hm : p∈List.range' 2 1982 := by
      apply List.mem_range'.mpr
      exact ⟨p-2,by omega,by omega⟩
    have hfalse := (List.all_eq_true.mp ht) p hm
    have hne : n%p≠0 := of_decide_eq_true hfalse
    exact False.elim (hne (Nat.mod_eq_zero_of_dvd hd))

set_option maxRecDepth 10000
set_option maxHeartbeats 0

/-- Explicit witness certificate checked by ordinary Lean kernel reduction. -/
theorem anchor_certificate : ∀ k : Fin 59,
    trialCheck anchors[k.val]! = true ∧
    (k.val+1)*65536≤anchors[k.val]! ∧ anchors[k.val]!<(k.val+2)*65536 := by decide

theorem anchor_prime (k : Nat) (hk : k<59) : Prime anchors[k]! := by
  have hc := anchor_certificate ⟨k,hk⟩
  apply trialCheck_sound _ (by omega) (by omega) hc.1

theorem anchor_interval (k : Nat) (hk : k<59) :
    (k+1)*65536≤anchors[k]! ∧ anchors[k]!<(k+2)*65536 :=
  (anchor_certificate ⟨k,hk⟩).2

/-- Consecutiveness is stated mathematically, independently of any narrowed buffer. -/
def Consecutive (p q : Nat) : Prop :=
  Prime p ∧ Prime q ∧ p<q ∧ ∀ a, Prime a → p<a → a<q → False

/-- One prime in every65536-integer block gives the required pre-cast bound. -/
theorem consecutive_gap_bound (p q : Nat) (hc : Consecutive p q) (hq : q<H) :
    q-p<131072 := by
  have hpq := hc.2.2.1
  have hpH : p<H := by omega
  by_cases hl : p/65536<59
  · let k := p/65536
    have ha := anchor_interval k hl
    have hprime := anchor_prime k hl
    have hp : p<anchors[k]! := by
      change p<anchors[p/65536]!
      dsimp only [k] at ha
      omega
    have hqa : q≤anchors[k]! := by
      by_cases h : q≤anchors[k]!
      · exact h
      · exact False.elim (hc.2.2.2 _ hprime hp (by omega))
    dsimp [k] at ha hqa
    omega
  · unfold H at hpH hq
    omega

/-- Each adjacent pair in the actual exact prime prefix is consecutive. -/
theorem prefix_pair_consecutive (X i : Nat) (hi : i+1<(primesBelow X).length) :
    Consecutive (primesBelow X)[i]! (primesBelow X)[i+1]! := by
  have hi0 : i<(primesBelow X).length := by omega
  refine ⟨enumerated_prime hi0,enumerated_prime hi,
    enumerated_increasing hi0 hi (by omega),?_⟩
  intro a ha hpa haq
  have hqH : (primesBelow X)[i+1]!<X :=
    ((mem_primesBelow X _).mp (by rw [getElem!_pos (primesBelow X) (i+1) hi]; exact List.getElem_mem hi)).1
  have hamem : a∈primesBelow X := (mem_primesBelow X a).mpr ⟨by omega,ha⟩
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hamem
  have hej : (primesBelow X)[j]! = a := by rw [getElem!_pos (primesBelow X) j hj]; exact he
  by_cases hjp : j≤i
  · have hle : (primesBelow X)[j]!≤(primesBelow X)[i]! := by
      by_cases heq : j=i
      · subst j; omega
      · exact Nat.le_of_lt (enumerated_increasing hj hi0 (by omega))
    omega
  · have hle : (primesBelow X)[i+1]!≤(primesBelow X)[j]! := by
      by_cases heq : j=i+1
      · subst j; omega
      · exact Nat.le_of_lt (enumerated_increasing hi hj (by omega))
    omega

theorem prefix_index_mem (X i : Nat) (hi : i<(primesBelow X).length) :
    (primesBelow X)[i]!∈primesBelow X := by
  rw [getElem!_pos (primesBelow X) i hi]
  exact List.getElem_mem hi

theorem prefix_gap_bound (i : Nat) (hi : i+1<(primesBelow H).length) :
    (primesBelow H)[i+1]!-(primesBelow H)[i]!<131072 := by
  apply consecutive_gap_bound _ _ (prefix_pair_consecutive H i hi)
  exact ((mem_primesBelow H _).mp (prefix_index_mem H (i+1) hi)).1

/-- Exact half-gap narrowing before main.cu1099's uint16 cast, including every
    source initialization indexi≥1. This is not inferred from post-cast max_gap. -/
theorem prefix_halfGap_u16 (i : Nat) (hi : i+1<(primesBelow H).length) :
    ((primesBelow H)[i+1]!-(primesBelow H)[i]!)/2<65536 ∧
    (BitVec.ofNat 16 (((primesBelow H)[i+1]!-(primesBelow H)[i]!)/2)).toNat =
      ((primesBelow H)[i+1]!-(primesBelow H)[i]!)/2 := by
  have hg := prefix_gap_bound i hi
  have hh : ((primesBelow H)[i+1]!-(primesBelow H)[i]!)/2<65536 := by omega
  refine ⟨hh,?_⟩
  simp only [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hh

theorem odd_prefix_pair_even (X i : Nat) (h1 : 1≤i) (hi : i+1<(primesBelow X).length) :
    ((primesBelow X)[i+1]!-(primesBelow X)[i]!)%2=0 := by
  have hp : (primesBelow X)[i]!%2=1 := by
    have hh := enumerated_tail_odd (X:=X) (i:=i-1) (by omega)
    simpa only [show i-1+1=i by omega] using hh
  have hq := enumerated_tail_odd (X:=X) (i:=i) hi
  omega

theorem initial_halfGap_exact (i : Nat) (h1 : 1≤i) (hi : i+1<(primesBelow H).length) :
    2*(((primesBelow H)[i+1]!-(primesBelow H)[i]!)/2)=
      (primesBelow H)[i+1]!-(primesBelow H)[i]! := by
  have he := odd_prefix_pair_even H i h1 hi
  omega

/-- Literal uint64 subtract, logical shift and uint16 narrowing, for bounded
    increasing source prime entries. -/
def sourceHalfGap (p q : Nat) : BitVec 16 :=
  (((BitVec.ofNat 64 q)-(BitVec.ofNat 64 p)) >>> (1 : Nat)).setWidth 16

theorem sourceHalfGap_exact (p q : Nat) (hpq : p≤q) (hq : q<2^64) (hg : q-p<131072) :
    (sourceHalfGap p q).toNat=(q-p)/2 := by
  have hp : p<2^64 := by omega
  have hpcast : (BitVec.ofNat 64 p).toNat=p := Nat.mod_eq_of_lt hp
  have hqcast : (BitVec.ofNat 64 q).toNat=q := Nat.mod_eq_of_lt hq
  have hle : (BitVec.ofNat 64 p)≤(BitVec.ofNat 64 q) := by
    simpa only [BitVec.le_def,hpcast,hqcast] using hpq
  simp only [sourceHalfGap, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_sub_of_le hle,hpcast,hqcast,Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (by omega)

theorem source_initial_cast_exact (i : Nat) (hi : i+1<(primesBelow H).length) :
    (sourceHalfGap (primesBelow H)[i]! (primesBelow H)[i+1]!).toNat=
      ((primesBelow H)[i+1]!-(primesBelow H)[i]!)/2 := by
  have hpq := (prefix_pair_consecutive H i hi).2.2.1
  have hq := ((mem_primesBelow H _).mp (prefix_index_mem H (i+1) hi)).1
  have hH : H<2^64 := by change 3932160<2^64; omega
  exact sourceHalfGap_exact _ _ (by omega) (Nat.lt_trans hq hH) (prefix_gap_bound i hi)

end Gilbreath.InitialGapBounds
