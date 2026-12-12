import Gilbreath.RootCorrection

set_option maxRecDepth 10000
set_option exponentiation.threshold 4096

namespace Gilbreath.Binary64Root

/-- Exact nonnegative binary64 values with common denominator 2^1074. -/
def denominator : Nat := 2^1074
def exponent (raw:Nat) : Nat := raw/2^52%2048
def fraction (raw:Nat) : Nat := raw%2^52
def scaled (raw:Nat) : Nat :=
  if exponent raw=0 then fraction raw else (2^52+fraction raw)*2^(exponent raw-1)

def PositiveFinite (raw:Nat) : Prop := raw<2^63 ∧ exponent raw<2047

def encodeBinade (n e:Nat) : Nat := (e+1023)*2^52+(n-2^e)*2^(52-e)

theorem encodeBinade_exact (n e:Nat) (he:e≤52) (hl:2^e≤n) (hu:n<2^(e+1)) :
    PositiveFinite (encodeBinade n e) ∧ scaled (encodeBinade n e)=n*denominator := by
  have hpow:2^e*2^(52-e)=(2:Nat)^52 := by rw [←Nat.pow_add]; congr 1; omega
  have hf:(n-2^e)*2^(52-e)<(2:Nat)^52 := by
    have hs:n-2^e<2^e := by rw [Nat.pow_succ] at hu; omega
    have hm:=Nat.mul_lt_mul_of_pos_right hs (Nat.two_pow_pos (52-e))
    simpa only [hpow] using hm
  have hex:exponent (encodeBinade n e)=e+1023 := by
    unfold exponent encodeBinade
    have hd:((e+1023)*2^52+(n-2^e)*2^(52-e))/2^52=e+1023 := by omega
    rw [hd,Nat.mod_eq_of_lt (by omega)]
  have hfr:fraction (encodeBinade n e)=(n-2^e)*2^(52-e) := by
    unfold fraction encodeBinade
    omega
  refine ⟨⟨?_,by rw [hex]; omega⟩,?_⟩
  · unfold encodeBinade
    have hm:=Nat.mul_le_mul_right (2^52) (show e+1023≤1075 by omega)
    omega
  · unfold scaled
    rw [hex,hfr]
    simp only [show e+1023≠0 by omega,↓reduceIte]
    have hsum:(2:Nat)^52+(n-2^e)*2^(52-e)=n*2^(52-e) := by
      rw [Nat.sub_mul,hpow]
      have hm:=Nat.mul_le_mul_right (2^(52-e)) hl
      rw [hpow] at hm
      omega
    rw [hsum,Nat.mul_assoc,←Nat.pow_add]
    exact congrArg (fun k=>n*2^k) (show 52-e+(e+1023-1)=1074 by omega)

def encodeInteger (n:Nat) : Nat := if n=0 then 0 else encodeBinade n n.log2

theorem encodeInteger_exact (n:Nat) (hn:n<2^53) :
    PositiveFinite (encodeInteger n) ∧ scaled (encodeInteger n)=n*denominator := by
  unfold encodeInteger
  split
  · rename_i hz; subst n; simp [PositiveFinite,scaled,exponent,fraction]
  · rename_i hz
    have he:n.log2≤52 := by have h:=(Nat.log2_lt hz).mpr hn; omega
    exact encodeBinade_exact n n.log2 he (Nat.log2_self_le hz) Nat.lt_log2_self

def encodePower (e:Nat) : Nat := (e+1023)*2^52

theorem encodePower_exact (e:Nat) (he:e≤1023) :
    PositiveFinite (encodePower e) ∧ scaled (encodePower e)=2^e*denominator := by
  have hex:exponent (encodePower e)=e+1023 := by
    unfold exponent encodePower
    rw [Nat.mul_div_cancel _ (by decide:0<2^52)]
    exact Nat.mod_eq_of_lt (by omega)
  have hf:fraction (encodePower e)=0 := by unfold fraction encodePower; omega
  refine ⟨⟨?_,by rw [hex]; omega⟩,?_⟩
  · unfold encodePower
    have hm:=Nat.mul_le_mul_right (2^52) (show e+1023≤2046 by omega)
    omega
  · unfold scaled
    rw [hex,hf]
    simp only [Nat.add_zero,show e+1023≠0 by omega,↓reduceIte]
    unfold denominator
    rw [←Nat.pow_add,←Nat.pow_add]
    exact congrArg (fun k=>(2:Nat)^k) (by omega)

/-- Necessary nearest-even conversion condition, quantified over all finite
    nonnegative representations; ties may be narrowed by even-significand rules. -/
def IntegerRounded (n raw:Nat) : Prop := PositiveFinite raw ∧
  ∀other, PositiveFinite other →
    Int.natAbs ((scaled raw:Int)-(n*denominator:Int)) ≤
      Int.natAbs ((scaled other:Int)-(n*denominator:Int))

theorem integer_conversion_exact (n raw:Nat) (hn:n<2^53) (hr:IntegerRounded n raw) :
    scaled raw=n*denominator := by
  have he:=encodeInteger_exact n hn
  have hh:=hr.2 (encodeInteger n) he.1
  rw [he.2] at hh
  omega

/-- Midpoint characterization implied by nearest-even square-root rounding.
    Comparing squared midpoints avoids a real-number library and is exact for
    all nonnegative finite values, including subnormals and zero. -/
def SqrtRounded (input raw:Nat) : Prop := PositiveFinite raw ∧
  ∀other, PositiveFinite other →
    (scaled raw<scaled other → 4*scaled input*denominator≤(scaled raw+scaled other)^2) ∧
    (scaled other<scaled raw → (scaled raw+scaled other)^2≤4*scaled input*denominator)

theorem integer_conversion_upper (n raw:Nat) (hn:n≤10^18) (hr:IntegerRounded n raw) :
    scaled raw≤2^60*denominator := by
  have he:=encodePower_exact 60 (by decide)
  have hh:=hr.2 (encodePower 60) he.1
  rw [he.2] at hh
  have hi:=Nat.mul_le_mul_right denominator (show n≤2^60 by omega)
  omega

theorem square_double (c:Nat) : (c+c)*(c+c)=4*(c*c) := by
  simp only [Nat.add_mul,Nat.mul_add]
  omega

theorem sqrt_rounding_upper (input raw candidate:Nat) (hc:PositiveFinite candidate)
    (hinput:scaled input*denominator≤scaled candidate*scaled candidate)
    (hr:SqrtRounded input raw) : scaled raw≤scaled candidate := by
  by_cases hb:scaled raw≤scaled candidate
  · exact hb
  · have ht:= (hr.2 candidate hc).2 (by omega)
    have hm:=Nat.mul_le_mul_left 4 hinput
    have hs:=Nat.mul_self_lt_mul_self
      (show scaled candidate+scaled candidate<scaled raw+scaled candidate by omega)
    rw [square_double] at hs
    simp only [Nat.pow_two,Nat.mul_assoc] at ht hm hs
    omega

theorem sqrt_conversion_upper (n input raw:Nat) (hn:n≤10^18)
    (hi:IntegerRounded n input) (hr:SqrtRounded input raw) :
    scaled raw≤2^30*denominator := by
  have he:=encodePower_exact 30 (by decide)
  have hb:=integer_conversion_upper n input hn hi
  have hc:scaled input*denominator≤scaled (encodePower 30)*scaled (encodePower 30) := by
    rw [he.2]
    have hh:=Nat.mul_le_mul_right denominator hb
    have hpow:(2:Nat)^60=2^30*2^30 := by decide
    rw [hpow] at hh
    exact Nat.le_trans hh (Nat.le_of_eq (by ac_rfl))
  have h:=sqrt_rounding_upper input raw (encodePower 30) he.1 hc hr
  simpa only [he.2] using h

def castUnsigned (raw:Nat) : Nat := scaled raw/denominator

theorem denominator_positive : 0<denominator := Nat.two_pow_pos 1074

theorem sqrt_cast_bound (n input raw:Nat) (hn:n≤10^18)
    (hi:IntegerRounded n input) (hr:SqrtRounded input raw) : castUnsigned raw≤2^30 := by
  have hh:=sqrt_conversion_upper n input raw hn hi hr
  have hd:=Nat.div_le_div_right hh (c:=denominator)
  simpa only [castUnsigned,Nat.mul_div_cancel _ denominator_positive] using hd

theorem small_root_sufficient (n input raw:Nat) (hn:n≤1000004096)
    (hi:IntegerRounded n input) (hr:SqrtRounded input raw) :
    n<(castUnsigned raw+1+1)*(castUnsigned raw+1+1) ∧ castUnsigned raw+1<2^32 := by
  have hc:=sqrt_cast_bound n input raw (by omega) hi hr
  have hin:=integer_conversion_exact n input (by omega) hi
  let q:=castUnsigned raw+1
  have hq:q<2^53 := by dsimp [q]; omega
  have he:=encodeInteger_exact q hq
  have hlo:scaled raw<q*denominator := by
    have hm:=Nat.mod_lt (scaled raw) denominator_positive
    have hd:=Nat.mod_add_div (scaled raw) denominator
    rw [Nat.mul_comm denominator (scaled raw/denominator)] at hd
    dsimp [q,castUnsigned]
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have hs:4*(n*denominator)*denominator≤(scaled raw+q*denominator)^2 := by
    have h:=(hr.2 (encodeInteger q) he.1).1 (by rw [he.2]; exact hlo)
    simpa only [hin,he.2] using h
  have hm:=Nat.mul_self_le_mul_self
    (show scaled raw+q*denominator≤q*denominator+q*denominator by omega)
  rw [square_double] at hm
  simp only [Nat.pow_two] at hs
  have hbound: n*(4*(denominator*denominator))≤q*q*(4*(denominator*denominator)) := by
    have hh:=Nat.le_trans hs hm
    calc
      n*(4*(denominator*denominator))=4*(n*denominator)*denominator := by ac_rfl
      _≤4*(q*denominator*(q*denominator)) := hh
      _=q*q*(4*(denominator*denominator)) := by ac_rfl
  have hpos:0<4*(denominator*denominator) := Nat.mul_pos (by decide)
    (Nat.mul_pos denominator_positive denominator_positive)
  have hns:=Nat.le_of_mul_le_mul_right hbound hpos
  have hstrict:=Nat.mul_self_lt_mul_self (show q<q+1 by omega)
  dsimp [q] at hns hstrict
  exact ⟨by omega,by omega⟩

end Gilbreath.Binary64Root
