import Std

namespace Gilbreath.Wheel

/-- The exact residue and step arrays from common.h. -/
def residue (w : Nat) : Nat := [1,7,11,13,17,19,23,29][w % 8]!
def dq (w : Nat) : Nat := [6,4,2,4,2,4,6,2][w % 8]!
def toBit (r : Nat) : Nat :=
  [255,0,255,255,255,255,255,1,255,255,255,2,255,3,255,
   255,255,4,255,5,255,255,255,6,255,255,255,255,255,7][r % 30]!
def productResidue (pc w : Nat) : Nat := residue pc * residue w % 30
def bitLut (pc w : Nat) : Nat := toBit (productResidue pc w)
def carryLut (pc w : Nat) : Nat :=
  (productResidue pc w + residue pc * dq w - productResidue pc (w+1)) / 30
/-- Arithmetic spelling of the host OR of eight disjoint nibbles. -/
def pack (f : Nat → Nat) : Nat := (List.range 8).foldl (fun acc w => acc + f w * 16^w) 0
def nibble (v w : Nat) : Nat := v / 16^w % 16
def bitPacked (pc : Nat) : Nat := pack (bitLut pc)
def carryPacked (pc : Nat) : Nat := pack (carryLut pc)
def dqPacked : Nat := 0x26424246

theorem wheel_finite : ∀ pc w : Fin 8,
    residue pc.val < 30 ∧ dq w.val ≤ 6 ∧ bitLut pc.val w.val < 8 ∧
    carryLut pc.val w.val < 8 ∧
    residue (bitLut pc.val w.val) = productResidue pc.val w.val ∧
    productResidue pc.val w.val + residue pc.val * dq w.val =
      30 * carryLut pc.val w.val + productResidue pc.val (w.val+1) := by decide

theorem nibbles_exact : ∀ pc w : Fin 8,
    nibble (bitPacked pc.val) w.val = bitLut pc.val w.val ∧
    nibble (carryPacked pc.val) w.val = carryLut pc.val w.val ∧
    nibble dqPacked w.val = dq w.val := by decide

theorem residue_advance : ∀ w : Fin 8,
    residue w.val + dq w.val = residue (w.val+1) + (if w.val=7 then 30 else 0) := by decide

theorem wheel_coprime : ∀ r : Fin 30,
    (Nat.gcd r.val 30 = 1 ↔ toBit r.val < 8) := by decide

theorem residue_roundtrip : ∀ w : Fin 8, toBit (residue w.val) = w.val := by decide

/-- Byte distance after k of the source's unrolled phases, starting at phase zero. -/
def offset (pq pc k : Nat) : Nat :=
  ((List.range k).map (fun w => pq * dq w + carryLut pc w)).sum

theorem phase_constants : ∀ pc : Fin 8,
    ((List.range 8).map dq).sum = 30 ∧
    ((List.range 8).map (carryLut pc.val)).sum = residue pc.val := by decide

/-- Exact 8-phase period; no hypothesis asserts marking completeness. -/
theorem eight_phase_period (pq : Nat) (pc : Fin 8) :
    offset pq pc.val 8 = 30*pq + residue pc.val := by
  have h := phase_constants pc
  rcases pc with ⟨pc,hpc⟩
  have hp : pc=0 ∨ pc=1 ∨ pc=2 ∨ pc=3 ∨ pc=4 ∨ pc=5 ∨ pc=6 ∨ pc=7 := by omega
  rcases hp with h|h|h|h|h|h|h|h <;> subst pc <;>
    simp [offset, dq, carryLut, productResidue, residue, List.range_succ, List.sum_cons] <;> omega

/-- Host loop's actual OR/shift construction, in 32-bit words. -/
def packSource (f : Nat → Nat) : BitVec 32 :=
  (List.range 8).foldl (fun acc w => acc ||| ((BitVec.ofNat 32 (f w)) <<< (w*4))) 0

theorem host_pack_exact : ∀ pc : Fin 8,
    (packSource (bitLut pc.val)).toNat=bitPacked pc.val ∧
    (packSource (carryLut pc.val)).toNat=carryPacked pc.val := by decide

/-- Exact source bitwise nibble extraction, including the &7 mask. -/
theorem source_nibbles : ∀ pc w : Fin 8,
    (((BitVec.ofNat 32 (bitPacked pc.val)) >>> (w.val*4)) &&& 7).toNat = bitLut pc.val w.val ∧
    (((BitVec.ofNat 32 (carryPacked pc.val)) >>> (w.val*4)) &&& 7).toNat = carryLut pc.val w.val ∧
    (((BitVec.ofNat 32 dqPacked) >>> (w.val*4)) &&& 7).toNat = dq w.val := by decide

/-- Every unrolled prefix has exactly the byte displacement of its wheel product. -/
theorem unrolled_prefix (pq : Nat) : ∀ pc k : Fin 8,
    30 * offset pq pc.val k.val + productResidue pc.val k.val =
    productResidue pc.val 0 + (30*pq+residue pc.val)*(residue k.val-1) := by
  intro ⟨pc,hpc⟩ ⟨k,hk⟩
  have hp : pc=0 ∨ pc=1 ∨ pc=2 ∨ pc=3 ∨ pc=4 ∨ pc=5 ∨ pc=6 ∨ pc=7 := by omega
  have hh : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
  rcases hp with h|h|h|h|h|h|h|h <;> subst pc <;>
    rcases hh with h|h|h|h|h|h|h|h <;> subst k <;>
    simp [offset, dq, carryLut, productResidue, residue, List.range_succ, List.sum_cons] <;> omega

/-- Mathematical high product and exact source correction branch. -/
def mulhi (bits x y : Nat) : Nat := x*y / 2^bits
def correctedQuotient (n p q : Nat) : Nat := if n-q*p ≥ p then q+1 else q

/-- The correction branch is exact once a quotient is at most one low.
This is a proved local lemma, not a proof that Barrett supplies that approximation. -/
theorem correction_exact (n p q : Nat) (_hp : 0<p)
    (hlo : q*p ≤ n) (hhi : n < (q+2)*p) :
    correctedQuotient n p q = n/p := by
  unfold correctedQuotient
  split <;> rename_i hc
  · symm
    apply (Nat.div_eq_of_lt_le (k := q+1)) <;> simp_all [Nat.add_mul] <;> omega
  · symm
    apply (Nat.div_eq_of_lt_le (k := q)) <;> simp_all [Nat.add_mul] <;> omega

/-- Floor reciprocal multiplication is at most one quotient low when n < M. -/
theorem reciprocal_estimate (M n p : Nat) (hM : 0<M) (hp : 0<p) (hn : n<M) :
    let q := n*(M/p)/M
    q*p ≤ n ∧ n < (q+2)*p := by
  let inv := M/p
  let q := n*inv/M
  have hi : inv*p ≤ M := Nat.div_mul_le_self M p
  have hr : M%p < p := Nat.mod_lt M hp
  have he : M%p + inv*p = M := by
    simpa [inv, Nat.mul_comm] using Nat.mod_add_div M p
  have hq : q*M ≤ n*inv := Nat.div_mul_le_self (n*inv) M
  have hq' : n*inv < (q+1)*M := by
    exact (Nat.div_lt_iff_lt_mul hM).mp (show n*inv/M < q+1 by omega)
  have hlo : q*p*M ≤ n*M := calc
    q*p*M = q*M*p := by ac_rfl
    _ ≤ n*inv*p := Nat.mul_le_mul_right p hq
    _ = n*(inv*p) := Nat.mul_assoc _ _ _
    _ ≤ n*M := Nat.mul_le_mul_left n hi
  have hsmall : n*(M%p) < M*p := calc
    n*(M%p) ≤ n*p := Nat.mul_le_mul_left n (Nat.le_of_lt hr)
    _ < M*p := Nat.mul_lt_mul_of_pos_right hn hp
  have hlarge : n*M < (q+2)*p*M := calc
    n*M = n*(M%p) + n*inv*p := calc
      n*M = n*(M%p+inv*p) := congrArg (fun x => n*x) he.symm
      _ = _ := by simp [Nat.mul_add, Nat.mul_assoc]
    _ < M*p + (q+1)*M*p := Nat.add_lt_add hsmall (Nat.mul_lt_mul_of_pos_right hq' hp)
    _ = (q+2)*p*M := by
      rw [show q+2=(q+1)+1 by omega]
      simp only [Nat.add_mul, Nat.one_mul]
      ac_rfl
  exact ⟨Nat.le_of_mul_le_mul_right hlo hM, Nat.lt_of_mul_lt_mul_right hlarge⟩

/-- Exact corrected Barrett quotient, using the source floor reciprocal. -/
theorem barrett_exact (bits n p : Nat) (hp : 0<p) (hn : n<2^bits) :
    correctedQuotient n p (mulhi bits n (2^bits/p)) = n/p := by
  have hM : 0<2^bits := Nat.two_pow_pos bits
  have h := reciprocal_estimate (2^bits) n p hM hp hn
  exact correction_exact n p _ hp h.1 h.2

/-- Exact magic division by 30, as used twice by the CUDA initializer. -/
theorem magic30_exact (n : Nat) (hn : n < 2^60) :
    (n * 0x8888888888888889 / 2^64) / 16 = n/30 := by
  omega

/-- Source's branchless threshold chain; the qr>29 branch is unreachable after /30. -/
def selectPhase (qr : Nat) : Nat :=
  if qr>29 then 0 else if qr>23 then 7 else if qr>19 then 6 else
  if qr>17 then 5 else if qr>13 then 4 else if qr>11 then 3 else
  if qr>7 then 2 else if qr>1 then 1 else 0

theorem selectPhase_finite : ∀ r : Fin 30,
    selectPhase r.val < 8 ∧ r.val ≤ residue (selectPhase r.val) ∧
    residue (selectPhase r.val) ≤ r.val+5 ∧
    (∀ w : Fin 8, r.val ≤ residue w.val → residue (selectPhase r.val) ≤ residue w.val) := by decide

def adjust (q : Nat) : Nat := (q/30)*30 + residue (selectPhase (q%30))

theorem adjust_bounds (q : Nat) : q ≤ adjust q ∧ adjust q ≤ q+5 := by
  have h := selectPhase_finite ⟨q%30, Nat.mod_lt q (by decide)⟩
  have hlo : q%30 ≤ residue (selectPhase (q%30)) := h.2.1
  have hhi : residue (selectPhase (q%30)) ≤ q%30+5 := h.2.2.1
  unfold adjust
  omega

theorem inverse_residue_finite : ∀ r : Fin 30,
    toBit r.val<8 → residue (toBit r.val)=r.val := by decide

theorem adjust_coprime (q : Nat) : toBit (adjust q%30)<8 := by
  have hs := (selectPhase_finite ⟨q%30, Nat.mod_lt q (by decide)⟩).1
  have hround := residue_roundtrip ⟨selectPhase (q%30),hs⟩
  have hres := (wheel_finite ⟨selectPhase (q%30),hs⟩ ⟨0,by decide⟩).1
  change residue (selectPhase (q%30))<30 at hres
  have hmod : adjust q%30=residue (selectPhase (q%30)) := by unfold adjust; omega
  rw [hmod]
  exact hround ▸ hs

/-- The selected multiplier is the least wheel-eligible integer ≥q. -/
theorem adjust_least (q t : Nat) (hqt : q≤t) (ht : toBit (t%30)<8) : adjust q≤t := by
  have hs := selectPhase_finite ⟨q%30,Nat.mod_lt q (by decide)⟩
  have hi := inverse_residue_finite ⟨t%30,Nat.mod_lt t (by decide)⟩ ht
  have hm := hs.2.2.2 ⟨toBit (t%30),ht⟩
  have hres := (wheel_finite ⟨selectPhase (q%30),hs.1⟩ ⟨0,by decide⟩).1
  have hlow : q%30≤residue (selectPhase (q%30)) := hs.2.1
  have hmin : q%30≤t%30 → residue (selectPhase (q%30))≤t%30 := by
    intro hh
    have ht' : residue (toBit (t%30))=t%30 := hi
    have hm' : q%30≤residue (toBit (t%30)) →
        residue (selectPhase (q%30))≤residue (toBit (t%30)) := hm
    omega
  have hres' : residue (selectPhase (q%30))<30 := hres
  unfold adjust
  omega

/-- Finite host while-loop search result. For a true /30 remainder no wrap branch occurs. -/
def cpuSelectPhase (qr : Nat) : Nat :=
  ((List.range 8).find? (fun w => qr≤residue w)).getD 0

theorem cpu_select_exact : ∀ r : Fin 30,
    cpuSelectPhase r.val=selectPhase r.val := by decide

/-- Reference initializer, exact integer spelling of its quotient/wheel/packing steps. -/
def initReference (p L : Nat) : Nat :=
  let q := max ((L+p-1)/p) p
  let w := selectPhase (q%30)
  (p*adjust q/30)*8+w

/-- CUDA initializer using mathematical high products and corrected floor reciprocal. -/
def initBarrett (p L : Nat) : Nat :=
  let n := L+p-1
  let q := max (correctedQuotient n p (mulhi 64 n (2^64/p))) p
  let qq := mulhi 64 q 0x8888888888888889 / 16
  let qr := q-qq*30
  let w := selectPhase qr
  let qq := if qr>29 then qq+1 else qq
  let m := p*(qq*30+residue w)
  (mulhi 64 m 0x8888888888888889 / 16)*8+w

theorem init_stage_bounds (p L : Nat) (hp : 71≤p) (hpmax : p≤1000004096)
    (hL : L≤1000000020000000000) :
    let n := L+p-1
    let q := max (n/p) p
    n<2^64 ∧ q<2^60 ∧ p*adjust q<2^60 := by
  let n := L+p-1
  change n<2^64 ∧ max (n/p) p<2^60 ∧ p*adjust (max (n/p) p)<2^60
  have hn : n≤1000000021000004095 := by dsimp [n]; omega
  have hn64 : n<2^64 := by omega
  have hp0 : 0<p := by omega
  have hdiv : n/p≤n := Nat.div_le_self _ _
  have hq : max (n/p) p < 2^60 := by omega
  have hadj := (adjust_bounds (max (n/p) p)).2
  have hsquare := Nat.mul_le_mul hpmax hpmax
  have hmul : p*(n/p)≤n := by simpa [Nat.mul_comm] using Nat.div_mul_le_self n p
  have hbase : p*(max (n/p) p) ≤ 1000008192016777216 := by
    by_cases hc : n/p≤p
    · rw [Nat.max_eq_right hc]
      omega
    · rw [Nat.max_eq_left (by omega : p≤n/p)]
      omega
  have hprod := Nat.mul_le_mul_left p hadj
  rw [Nat.mul_add] at hprod
  have h5 := Nat.mul_le_mul_right 5 hpmax
  exact ⟨hn64,hq,by omega⟩

/-- The complete source initializer's arithmetic equals the division reference
under the user's bounds. CUDA instruction/memory semantics are a separate refinement. -/
theorem initBarrett_eq_reference (p L : Nat) (hp : 71≤p) (hpmax : p≤1000004096)
    (hL : L≤1000000020000000000) : initBarrett p L = initReference p L := by
  have hb := init_stage_bounds p L hp hpmax hL
  have hbar := barrett_exact 64 (L+p-1) p (by omega) hb.1
  have hmagic := magic30_exact (max ((L+p-1)/p) p) hb.2.1
  have hmod : max ((L+p-1)/p) p - (max ((L+p-1)/p) p)/30*30 =
      (max ((L+p-1)/p) p)%30 := by omega
  have hr : ¬ (max ((L+p-1)/p) p)%30>29 := by omega
  have hm := magic30_exact (p*adjust (max ((L+p-1)/p) p)) hb.2.2
  dsimp only [initBarrett, initReference]
  rw [hbar]
  simp only [mulhi, hmagic, hmod, hr, ite_false]
  exact congrArg (fun x => x*8+selectPhase ((max ((L+p-1)/p) p)%30)) hm

theorem init_packed_nonwrap (p L : Nat) (hp : 71≤p) (hpmax : p≤1000004096)
    (hL : L≤1000000020000000000) : initReference p L<2^64 := by
  have hb := (init_stage_bounds p L hp hpmax hL).2.2
  have hs := (selectPhase_finite ⟨(max ((L+p-1)/p) p)%30,Nat.mod_lt _ (by decide)⟩).1
  change selectPhase ((max ((L+p-1)/p) p)%30)<8 at hs
  dsimp only [initReference]
  omega

/-- Initial product is at least L and p^2; no overflow is needed to establish this fact. -/
theorem init_product_lower (p L : Nat) (hp : 0<p) :
    let q := max ((L+p-1)/p) p
    L≤p*adjust q ∧ p*p≤p*adjust q := by
  let n := L+p-1
  let q := max (n/p) p
  have hceil : L≤p*(n/p) := by
    have hm := Nat.mod_lt n hp
    have he := Nat.mod_add_div n p
    dsimp [n] at *
    omega
  have h1 := Nat.mul_le_mul_left p (Nat.le_max_left (n/p) p)
  have h2 := Nat.mul_le_mul_left p (Nat.le_max_right (n/p) p)
  have h3 := Nat.mul_le_mul_left p (adjust_bounds q).1
  change L≤p*adjust q ∧ p*p≤p*adjust q
  exact ⟨Nat.le_trans hceil (Nat.le_trans h1 h3),Nat.le_trans h2 h3⟩

theorem init_product_least (p L t : Nat) (hp : 0<p) (htp : p≤t)
    (hLt : L≤p*t) (ht : toBit (t%30)<8) :
    p*adjust (max ((L+p-1)/p) p) ≤ p*t := by
  have hceil : (L+p-1)/p≤t := by
    have hnum : L+p-1 < (t+1)*p := by
      simp only [Nat.add_mul, Nat.one_mul]
      rw [Nat.mul_comm t p]
      omega
    have hh := (Nat.div_lt_iff_lt_mul hp).mpr hnum
    omega
  have hmax : max ((L+p-1)/p) p≤t := by omega
  exact Nat.mul_le_mul_left p (adjust_least _ t hmax ht)

theorem reciprocal_u64 (p : Nat) (hp : 71≤p) : 2^64/p<2^64 := by
  exact Nat.div_lt_self (by decide) (by omega)

theorem adjusted_multiplier_nonwrap (p L : Nat) (hp : 71≤p) (hpmax : p≤1000004096)
    (hL : L≤1000000020000000000) : adjust (max ((L+p-1)/p) p)<2^64 := by
  have hq := (init_stage_bounds p L hp hpmax hL).2.1
  have ha := (adjust_bounds (max ((L+p-1)/p) p)).2
  omega

/-- Complete mathematical meaning of the initializer: its product uses the least
eligible multiplier satisfying the starting bound and p^2 cutoff. -/
theorem initializer_product_spec (p L : Nat) (hp : 71≤p) (hpmax : p≤1000004096)
    (hL : L≤1000000020000000000) :
    let q0 := max ((L+p-1)/p) p
    let q := adjust q0
    p ∣ p*q ∧ L≤p*q ∧ p*p≤p*q ∧ toBit (q%30)<8 ∧
    (∀ t, p≤t → L≤p*t → toBit (t%30)<8 → p*q≤p*t) ∧
    initBarrett p L = (p*q/30)*8 + selectPhase (q0%30) := by
  dsimp only
  have hp0 : 0<p := by omega
  have hlo := init_product_lower p L hp0
  refine ⟨Nat.dvd_mul_right p _,hlo.1,hlo.2,adjust_coprime _,?_,?_⟩
  · intro t htp hLt ht
    exact init_product_least p L t hp0 htp hLt ht
  · exact initBarrett_eq_reference p L hp hpmax hL

theorem initializer_decode (p L : Nat) (hp : 71≤p) (hpmax : p≤1000004096)
    (hL : L≤1000000020000000000) :
    let q0 := max ((L+p-1)/p) p
    initBarrett p L/8 = p*adjust q0/30 ∧
    initBarrett p L%8 = selectPhase (q0%30) := by
  have he := initBarrett_eq_reference p L hp hpmax hL
  have hs := (selectPhase_finite ⟨(max ((L+p-1)/p) p)%30,Nat.mod_lt _ (by decide)⟩).1
  change selectPhase ((max ((L+p-1)/p) p)%30)<8 at hs
  rw [he]
  dsimp only [initReference]
  omega

/-- The upper 32 bits of the 64-bit reciprocal are exactly floor(2^32/p). -/
theorem reciprocal_high32 (p : Nat) : (2^64/p)/2^32 = 2^32/p := by
  calc
    (2^64/p)/2^32 = (2^64/2^32)/p := by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm p]
    _ = _ := by rfl

end Gilbreath.Wheel
