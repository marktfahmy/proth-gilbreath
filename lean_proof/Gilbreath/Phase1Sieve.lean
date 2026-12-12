import Gilbreath.WheelBarrett

namespace Gilbreath.Phase1

/-- Source padded shared word maps, with shifts expressed as divisions. -/
def byteWord (rel : Nat) : Nat := rel/4 + rel/256
def hitWord (h : Nat) : Nat := h/32 + h/2048
def sliceWord (tid localWord : Nat) : Nat := 65*tid+localWord

theorem byteWord_slice (tid b : Nat) (hb : b<256) :
    byteWord (256*tid+b) = sliceWord tid (b/4) := by
  unfold byteWord sliceWord
  omega

theorem byteWord_bound (r : Nat) (hr : r<65536) : byteWord r < 16640 := by
  unfold byteWord; omega

theorem byteWord_no_padding (r : Nat) : byteWord r % 65 < 64 := by
  unfold byteWord
  omega

theorem byteWord_injective_words (a b : Nat) (he : byteWord a = byteWord b) :
    a/4 = b/4 := by
  unfold byteWord at he
  omega

theorem hitWord_byte (r bit : Nat) (hb : bit<8) :
    hitWord (8*r+bit) = byteWord r := by
  unfold hitWord byteWord
  omega

theorem hitWord_bound (h : Nat) (hh : h<524288) : hitWord h<16640 := by
  unfold hitWord; omega

theorem hit_encoding (r bit : Nat) (hb : bit<8) :
    (8*r+bit)/8=r ∧ (8*r+bit)%8=bit := by omega

theorem slice_disjoint (t u i j : Nat) (hi : i<64) (hj : j<64)
    (he : sliceWord t i = sliceWord u j) : t=u ∧ i=j := by
  unfold sliceWord at he
  omega

/-- Mathematical disjoint union used by cyclic split: suffix then prefix. -/
def inCyclicSplit (x split finish : Nat) : Prop :=
  (split ≤ x ∧ x<finish) ∨ (x<split ∧ x<finish)

theorem cyclic_split_exact (x split finish : Nat) :
    inCyclicSplit x split finish ↔ x<finish := by
  unfold inCyclicSplit; omega

theorem cyclic_split_disjoint (x split : Nat) : ¬ (split≤x ∧ x<split) := by omega

/-- Bounds for actual wheel additions under the user's prime range. -/
theorem wheel_step_u32 (p pq carry step rel : Nat)
    (hp : p≤1000004096) (hpq : pq=p/30)
    (hc : carry≤7) (hs : step≤6) (hr : rel<536870912) :
    rel + pq*step+carry < 2^32 := by
  have hq : pq≤33333469 := by omega
  have hm := Nat.mul_le_mul hq hs
  omega

theorem init_num_u64 (L p : Nat) (hL : L≤1000000020000000000)
    (hp : p≤1000004096) : L+p-1 < 2^64 := by omega

theorem gap_half_exact (a b : Nat) (hab : a<b) (he : (b-a)%2=0)
    (hg : b-a≤4096) :
    0<(b-a)/2 ∧ (b-a)/2≤2048 ∧ 2*((b-a)/2)=b-a := by omega

/-- The source period jumps preserve phase because eight wheel steps advance p bytes. -/
theorem period_jump (pq : Nat) (pc : Fin 8) (k rel : Nat) :
    rel + k * Gilbreath.Wheel.offset pq pc.val 8 =
    rel + k * (30*pq+Gilbreath.Wheel.residue pc.val) := by
  rw [Gilbreath.Wheel.eight_phase_period]

/-- The cyclic presieve address preserves divisibility for every prime dividing its period. -/
theorem presieve_mod_exact (b r P p : Nat) (hp : p ∣ P) :
    (30*(b%P)+r)%p = (30*b+r)%p := by
  simp [Nat.add_mod, Nat.mul_mod, Nat.mod_mod_of_dvd b hp]

theorem presieve_divisibility (b r P p : Nat) (hp : p ∣ P) :
    p ∣ (30*(b%P)+r) ↔ p ∣ (30*b+r) := by
  simp only [Nat.dvd_iff_mod_eq_zero, presieve_mod_exact b r P p hp]

/-- Products and groups used by the seven host-built tables. -/
def presievePeriod (g : Nat) : Nat := [1001,7429,899,1517,2021,3127,4087][g%7]!
def presieveGroup (g : Nat) : List Nat :=
  [[7,11,13],[17,19,23],[29,31],[37,41],[43,47],[53,59],[61,67]][g%7]!
theorem presieve_group_periods : ∀ g : Fin 7,
    (presieveGroup g.val).all (fun p => presievePeriod g.val % p == 0) = true := by decide

/-- Source offset +=4; one conditional subtraction is a true modulo. -/
theorem presieve_advance (o P : Nat) (hP : 4≤P) (ho : o<P) :
    (if o+4≥P then o+4-P else o+4) = (o+4)%P := by
  split <;> rename_i hc
  · rw [Nat.mod_eq_sub_mod (by omega : P≤o+4)]
    rw [Nat.mod_eq_of_lt (by omega : o+4-P<P)]
  · rw [Nat.mod_eq_of_lt (by omega : o+4<P)]

/-- Source bit position within a padded 32-bit word. -/
def withinWord (r bit : Nat) : Nat := 8*(r%4)+bit

theorem withinWord_exact (r bit : Nat) (hb : bit<8) :
    withinWord r bit < 32 ∧ withinWord r bit = (8*r+bit)%32 := by
  unfold withinWord; omega

theorem padded_address_injective (r s b c : Nat) (hb : b<8) (hc : c<8)
    (hw : byteWord r=byteWord s) (hbit : withinWord r b=withinWord s c) :
    r=s ∧ b=c := by
  have h := byteWord_injective_words r s hw
  unfold withinWord at hbit
  omega

/-- Every nonpadding word has a unique logical word preimage. -/
theorem padded_word_surjective (w : Nat) (hw : w<16640) (hn : w%65<64) :
    let r := 256*(w/65)+4*(w%65)
    r<65536 ∧ byteWord r=w := by
  dsimp only
  unfold byteWord
  omega

def periodQuotient (delta p : Nat) : Nat :=
  Gilbreath.Wheel.correctedQuotient delta p
    (Gilbreath.Wheel.mulhi 32 delta ((2^64/p)/2^32))

theorem periodQuotient_exact (delta p : Nat) (hp : 0<p) (hd : delta<2^32) :
    periodQuotient delta p=delta/p := by
  unfold periodQuotient
  rw [Gilbreath.Wheel.reciprocal_high32]
  exact Gilbreath.Wheel.barrett_exact 32 delta p hp hd

/-- The fast full-period jump never skips a hit beyond the target slice start.
The remaining distance is strictly less than one period. -/
theorem period_jump_no_overshoot (rel target p : Nat) (hp : 0<p)
    (hr : rel≤target) (hd : target-rel<2^32) :
    let dest := rel+periodQuotient (target-rel) p*p
    dest≤target ∧ target-dest<p := by
  rw [periodQuotient_exact _ _ hp hd]
  have hm := Nat.mod_lt (target-rel) hp
  have he := Nat.mod_add_div (target-rel) p
  rw [Nat.mul_comm p] at he
  dsimp only
  omega

end Gilbreath.Phase1
