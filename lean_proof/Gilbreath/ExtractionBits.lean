import Gilbreath.Extraction

namespace Gilbreath.Extraction

/-- Finite linear evaluation: no source count is fixed by the proof. -/
def dot (n : Nat) (counts coefficients : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | n+1 => dot n counts coefficients + coefficients n * counts n

theorem dot_add (n : Nat) (c a b : Nat → Nat) :
    dot n c (fun i => a i+b i) = dot n c a + dot n c b := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [dot, Nat.add_mul, ih]; omega

def shuffleStep (off : Nat) (v : Nat → Nat) (lane : Nat) : Nat :=
  if off≤lane then v lane+v (lane-off) else v lane

def shuffleRun (offsets : List Nat) (v : Nat → Nat) : Nat → Nat :=
  offsets.foldl (fun a off => shuffleStep off a) v

def coefficient (offsets : List Nat) (lane input : Nat) : Nat :=
  shuffleRun offsets (fun j => if j=input then 1 else 0) lane

theorem linear_step (n off : Nat) (c : Nat → Nat) (v : Nat → Nat)
    (a : Nat → Nat → Nat) (h : ∀ i, i<n → v i=dot n c (a i)) :
    ∀ i, i<n → shuffleStep off v i = dot n c (fun j => shuffleStep off (fun k => a k j) i) := by
  intro i hi
  unfold shuffleStep
  split
  · rw [h i hi, h (i-off) (by omega), ← dot_add]
  · exact h i hi

theorem linear_run (offsets : List Nat) (n : Nat) (c v : Nat → Nat)
    (a : Nat → Nat → Nat) (h : ∀ i, i<n → v i=dot n c (a i)) :
    ∀ i, i<n → shuffleRun offsets v i =
      dot n c (fun j => shuffleRun offsets (fun k => a k j) i) := by
  induction offsets generalizing v a with
  | nil => exact h
  | cons off rest ih =>
    exact ih _ _ (linear_step n off c v a h)

theorem dot_zero_of (n : Nat) (c a : Nat → Nat) (h : ∀ j, j<n → a j=0) :
    dot n c a=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [dot, h n (by omega), ih (by intro j hj; exact h j (by omega))]

theorem dot_delta (n i : Nat) (c : Nat → Nat) (hi : i<n) :
    dot n c (fun j => if j=i then 1 else 0)=c i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : i=n
    · subst i
      have hz := dot_zero_of n c (fun j => if j=n then 1 else 0)
        (by intro j hj; simp [show j≠n by omega])
      simp [dot, hz]
    · simp [dot, ih (by omega), Ne.symm he]

set_option maxRecDepth 10000
set_option maxHeartbeats 0

/-- Finite coefficients of the source's exact five simultaneous shuffle rounds. -/
theorem warp_coefficients : ∀ lane input : Fin 32,
    coefficient [1,2,4,8,16] lane.val input.val = (if input.val≤lane.val then 1 else 0) := by decide

theorem totals_coefficients : ∀ lane input : Fin 8,
    coefficient [1,2,4] lane.val input.val = (if input.val≤lane.val then 1 else 0) := by decide

theorem dot_congr (n : Nat) (c a b : Nat → Nat) (h : ∀ i, i<n → a i=b i) :
    dot n c a=dot n c b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [dot, dot, h n (by omega), ih (by intro j hj; exact h j (by omega))]

/-- Prefix sum as an explicit finite scalar evaluation. -/
def inclusive (n : Nat) (c : Nat → Nat) (lane : Nat) : Nat :=
  dot n c (fun i => if i≤lane then 1 else 0)

theorem warp_scan_exact (counts : Nat → Nat) (lane : Nat) (hl : lane<32) :
    shuffleRun [1,2,4,8,16] counts lane = inclusive 32 counts lane := by
  rw [linear_run [1,2,4,8,16] 32 counts counts (fun i j => if j=i then 1 else 0)
    (by intro i hi; exact (dot_delta 32 i counts hi).symm) lane hl]
  apply dot_congr
  intro j hj
  simpa [coefficient, eq_comm] using warp_coefficients ⟨lane,hl⟩ ⟨j,hj⟩

theorem totals_scan_exact (counts : Nat → Nat) (lane : Nat) (hl : lane<8) :
    shuffleRun [1,2,4] counts lane = inclusive 8 counts lane := by
  rw [linear_run [1,2,4] 8 counts counts (fun i j => if j=i then 1 else 0)
    (by intro i hi; exact (dot_delta 8 i counts hi).symm) lane hl]
  apply dot_congr
  intro j hj
  simpa [coefficient, eq_comm] using totals_coefficients ⟨lane,hl⟩ ⟨j,hj⟩

def prefixSum (c : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => prefixSum c n+c n

theorem dot_ones (n : Nat) (c : Nat → Nat) : dot n c (fun _ => 1)=prefixSum c n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [dot, prefixSum, ih]

theorem dot_prefix (n k : Nat) (c : Nat → Nat) (hk : k≤n) :
    dot n c (fun i => if i<k then 1 else 0)=prefixSum c k := by
  induction n with
  | zero =>
    have he : k=0 := by omega
    subst k
    rfl
  | succ n ih =>
    by_cases he : k=n+1
    · subst k
      rw [← dot_ones]
      apply dot_congr
      intro i hi
      simp [hi]
    · have hn : k≤n := by omega
      simp [dot, show ¬n<k by omega, ih hn]

theorem inclusive_prefix (n lane : Nat) (c : Nat → Nat) (hl : lane<n) :
    inclusive n c lane=prefixSum c (lane+1) := by
  unfold inclusive
  simpa only [Nat.lt_add_one_iff] using dot_prefix n (lane+1) c (by omega)

theorem prefix_add (c : Nat → Nat) (n m : Nat) :
    prefixSum c (n+m)=prefixSum c n+prefixSum (fun i => c (n+i)) m := by
  induction m with
  | zero => simp [prefixSum]
  | succ m ih =>
    change prefixSum c (n+m)+c (n+m) = prefixSum c n +
      (prefixSum (fun i => c (n+i)) m+c (n+m))
    rw [ih]
    omega

def warpTotal (counts : Nat → Nat) (warp : Nat) : Nat :=
  shuffleRun [1,2,4,8,16] (fun lane => counts (32*warp+lane)) 31

def sourceOffset (counts : Nat → Nat) (tid : Nat) : Nat :=
  let warp := tid/32
  let lane := tid%32
  let base := if warp=0 then 0 else shuffleRun [1,2,4] (warpTotal counts) (warp-1)
  base+shuffleRun [1,2,4,8,16] (fun j => counts (32*warp+j)) lane-counts tid

theorem warpTotal_exact (c : Nat → Nat) (w : Nat) :
    warpTotal c w=prefixSum (fun i => c (32*w+i)) 32 := by
  rw [warpTotal, warp_scan_exact _ 31 (by decide), inclusive_prefix 32 31 _ (by decide)]

theorem warp_totals_prefix (c : Nat → Nat) (w : Nat) :
    prefixSum (warpTotal c) w=prefixSum c (32*w) := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [prefixSum, ih, warpTotal_exact]
    rw [show 32*(w+1)=32*w+32 by omega, prefix_add]

theorem sourceOffset_exact (c : Nat → Nat) (tid : Nat) (ht : tid<256) :
    sourceOffset c tid=prefixSum c tid := by
  have hw : tid/32<8 := by omega
  have hl : tid%32<32 := Nat.mod_lt _ (by decide)
  have hdecomp : 32*(tid/32)+tid%32=tid := by omega
  have hbase : (if tid/32=0 then 0 else
      shuffleRun [1,2,4] (warpTotal c) (tid/32-1))=prefixSum c (32*(tid/32)) := by
    split
    · rename_i hz; simp [hz, prefixSum]
    · rename_i hn
      rw [totals_scan_exact _ _ (by omega), inclusive_prefix 8 _ _ (by omega)]
      rw [show tid/32-1+1=tid/32 by omega, warp_totals_prefix]
  dsimp only [sourceOffset]
  rw [hbase, warp_scan_exact _ _ hl, inclusive_prefix 32 _ _ hl]
  rw [← prefix_add, show 32*(tid/32)+(tid%32+1)=tid+1 by omega, prefixSum]
  omega

theorem prefixSum_primeOffset (chunks : List (List Nat)) (n : Nat) (hn : n≤chunks.length) :
    prefixSum (fun i => (chunks[i]!).length) n=primeOffset chunks n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefixSum, ih (by omega)]
    unfold primeOffset
    rw [List.take_succ_eq_append_getElem (by omega)]
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, Nat.add_zero, List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : n<chunks.length), Option.getD_some]

theorem sourceOffset_list (chunks : List (List Nat)) (tid : Nat)
    (hcount : chunks.length=256) (ht : tid<256) :
    sourceOffset (fun i => (chunks[i]!).length) tid = primeOffset chunks tid := by
  rw [sourceOffset_exact _ tid ht, prefixSum_primeOffset chunks tid (by omega)]

/-- Low-to-high enumeration of all set bits in the finite word. -/
def bitPositions : Nat → Nat → List Nat
  | 0, _ => []
  | width+1, x =>
    let tail := (bitPositions width (x/2)).map Nat.succ
    if x%2=1 then 0::tail else tail

def eraseLeast (x : Nat) : Nat := x &&& (x-1)

theorem bitPositions_zero (w : Nat) : bitPositions w 0=[] := by
  induction w with
  | zero => rfl
  | succ w ih => simp [bitPositions, ih]

theorem eraseLeast_div (x : Nat) :
    eraseLeast x / 2 = x/2 &&& ((x-1)/2) := Nat.and_div_two

theorem eraseLeast_even (x : Nat) (hx : x%2=0) :
    eraseLeast x / 2 = eraseLeast (x/2) := by
  rw [eraseLeast_div]
  congr 1
  omega

theorem eraseLeast_odd (x : Nat) (hx : x%2=1) : eraseLeast x/2=x/2 := by
  rw [eraseLeast_div, show (x-1)/2=x/2 by omega, Nat.and_self]

theorem eraseLeast_mod (x : Nat) : eraseLeast x%2=0 := by
  have h := Nat.and_mod_two_eq_one (a:=x) (b:=x-1)
  have hm := Nat.mod_lt (eraseLeast x) (by decide : 0<2)
  unfold eraseLeast at *
  omega

/-- Derived identity for the literal x &= x-1 update. -/
theorem bitPositions_erase (w x : Nat) :
    bitPositions w (eraseLeast x) = (bitPositions w x).tail := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih =>
    by_cases ho : x%2=1
    · simp [bitPositions, ho, eraseLeast_mod, eraseLeast_odd x ho]
    · have he : x%2=0 := by omega
      simp only [bitPositions, eraseLeast_mod, show ¬(0:Nat)=1 by decide, ↓reduceIte, ho]
      rw [eraseLeast_even x he, ih]
      simp

theorem bitPositions_mem (w x i : Nat) :
    i ∈ bitPositions w x ↔ i<w ∧ x.testBit i=true := by
  induction w generalizing x i with
  | zero => simp [bitPositions]
  | succ w ih =>
    cases i with
    | zero => by_cases ho : x%2=1 <;> simp [bitPositions, ho, Nat.testBit_zero]
    | succ i =>
      by_cases ho : x%2=1 <;>
        simp [bitPositions, ho, ih, Nat.testBit_succ]

theorem bitPositions_sorted (w x : Nat) : (bitPositions w x).Pairwise (·<·) := by
  induction w generalizing x with
  | zero => simp [bitPositions]
  | succ w ih =>
    have ht : ((bitPositions w (x/2)).map Nat.succ).Pairwise (·<·) := by
      rw [List.pairwise_map]
      exact (ih (x/2)).imp (by intro a b hab; omega)
    by_cases ho : x%2=1
    · simp only [bitPositions, ho, ↓reduceIte, List.pairwise_cons]
      refine ⟨?_, ht⟩
      intro a ha
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
      omega
    · simpa [bitPositions, ho] using ht

theorem bitPositions_length_bound (w x : Nat) : (bitPositions w x).length≤w := by
  induction w generalizing x with
  | zero => simp [bitPositions]
  | succ w ih => by_cases ho : x%2=1 <;> simp [bitPositions, ho] <;> have := ih (x/2) <;> omega

theorem bitPositions_empty (w x : Nat) (hx : x<2^w) :
    bitPositions w x=[] ↔ x=0 := by
  induction w generalizing x with
  | zero =>
    have he : x=0 := by simpa using hx
    simp [he, bitPositions]
  | succ w ih =>
    have hh : x/2<2^w := by rw [Nat.pow_succ] at hx; omega
    by_cases ho : x%2=1
    · simp [bitPositions, ho]; omega
    · have he : x%2=0 := by omega
      simp [bitPositions, ho, ih (x/2) hh]
      omega

/-- IEEE/CUDA ffs semantics: one plus the least set-bit index, or zero at zero. -/
def ffs32 (x : Nat) : Nat :=
  match (bitPositions 32 x).head? with
  | none => 0
  | some i => i+1

/-- Literal source loop body with a finite termination budget of at most32 hits. -/
def ffsLoop : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, x => if x=0 then [] else (ffs32 x-1)::ffsLoop fuel (eraseLeast x)

theorem ffsLoop_exact (fuel x : Nat) (hx : x<2^32)
    (hf : (bitPositions 32 x).length≤fuel) : ffsLoop fuel x=bitPositions 32 x := by
  induction fuel generalizing x with
  | zero =>
    have he : bitPositions 32 x=[] := List.eq_nil_of_length_eq_zero (by omega)
    simp [ffsLoop, he]
  | succ fuel ih =>
    by_cases hz : x=0
    · simp [ffsLoop, hz, bitPositions_zero]
    · have hn : bitPositions 32 x≠[] := by simpa [bitPositions_empty 32 x hx] using hz
      cases he : bitPositions 32 x with
      | nil => contradiction
      | cons b bs =>
        have hb : eraseLeast x<2^32 := Nat.lt_of_le_of_lt Nat.and_le_left hx
        have ht : bitPositions 32 (eraseLeast x)=bs := by rw [bitPositions_erase, he]; rfl
        have hlen : (bitPositions 32 (eraseLeast x)).length≤fuel := by
          rw [ht]; simp only [he, List.length_cons] at hf; omega
        simp only [ffsLoop, hz, ↓reduceIte, ffs32, he, List.head?_cons, Nat.add_sub_cancel,
          ih (eraseLeast x) hb hlen, ht]

/-- All and only zero sieve bits survive the source bit loop, in increasing order. -/
theorem source_word_exact (sieve : BitVec 32) :
    ffsLoop 32 (~~~sieve).toNat=bitPositions 32 (~~~sieve).toNat ∧
    (ffsLoop 32 (~~~sieve).toNat).Pairwise (·<·) ∧
    ∀ i, i∈ffsLoop 32 (~~~sieve).toNat ↔ i<32 ∧ sieve.getLsbD i=false := by
  have he := ffsLoop_exact 32 (~~~sieve).toNat (BitVec.isLt _) (bitPositions_length_bound _ _)
  refine ⟨he, ?_, ?_⟩
  · rw [he]; exact bitPositions_sorted _ _
  · intro i
    rw [he, bitPositions_mem]
    simp only [BitVec.testBit_toNat, BitVec.getLsbD_not]
    by_cases hi : i<32 <;> simp [hi]

theorem prefix_succ_shift (c : Nat → Nat) (n : Nat) :
    prefixSum c (n+1)=c 0+prefixSum (fun i => c (i+1)) n := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih => rw [prefixSum, ih]; simp only [prefixSum]; omega

theorem bitPositions_length (w x : Nat) :
    (bitPositions w x).length=prefixSum (fun i => (x.testBit i).toNat) w := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih =>
    rw [prefix_succ_shift]
    have he : (fun i => (x.testBit (i+1)).toNat)=
        (fun i => ((x/2).testBit i).toNat) := by funext i; rw [Nat.testBit_succ]
    rw [he, ← ih (x/2)]
    by_cases ho : x%2=1 <;> simp [bitPositions, ho, Nat.testBit_zero, Nat.add_comm]

theorem cpopRec_prefix (x : BitVec w) (n acc : Nat) :
    x.cpopNatRec n acc = prefixSum (fun i => (x.getLsbD i).toNat) n+acc := by
  induction n generalizing acc with
  | zero => simp [BitVec.cpopNatRec, prefixSum]
  | succ n ih => rw [BitVec.cpopNatRec_succ, ih]; simp only [prefixSum]; omega

theorem source_word_popcount (sieve : BitVec 32) :
    (ffsLoop 32 (~~~sieve).toNat).length=(~~~sieve).cpop.toNat := by
  rw [(source_word_exact sieve).1, bitPositions_length, BitVec.toNat_cpop, cpopRec_prefix]
  simp only [BitVec.testBit_toNat, Nat.add_zero]

/-- The source's ffs-minus-one result is the true least set bit, not an
    arbitrary matching bit. The numeric sign of the int cast changes no bit. -/
theorem ffs32_least (x : BitVec 32) (hx : x≠0) :
    ffs32 x.toNat-1=x.ctz.toNat := by
  have hn : bitPositions 32 x.toNat≠[] := by
    intro he
    have hz := (bitPositions_empty 32 x.toNat (BitVec.isLt x)).mp he
    apply hx
    apply BitVec.eq_of_toNat_eq
    simpa using hz
  cases he : bitPositions 32 x.toNat with
  | nil => contradiction
  | cons b bs =>
    have hb : b<32 ∧ x.toNat.testBit b=true := (bitPositions_mem 32 x.toNat b).mp (by rw [he]; simp)
    have ht : x.toNat.testBit x.ctz.toNat=true := BitVec.getLsbD_true_ctz_of_ne_zero hx
    have hc : x.ctz.toNat<32 := by
      have h := (BitVec.ctz_lt_iff_ne_zero (x:=x)).mpr hx
      simpa [BitVec.lt_def] using h
    have hm : x.ctz.toNat∈b::bs := by rw [← he]; exact (bitPositions_mem _ _ _).mpr ⟨hc,ht⟩
    have hge : x.ctz.toNat≤b := by
      by_cases h : b<x.ctz.toNat
      · have hf := BitVec.getLsbD_false_of_lt_ctz (x:=x) (i:=b) h
        change x.toNat.testBit b=false at hf
        rw [hb.2] at hf
        contradiction
      · omega
    have hle : b≤x.ctz.toNat := by
      rcases List.mem_cons.mp hm with hh | hh
      · omega
      · have hp := bitPositions_sorted 32 x.toNat
        rw [he, List.pairwise_cons] at hp
        have := hp.1 _ hh
        omega
    simp [ffs32, he]
    omega

theorem source_erase_bitvec (x : BitVec 32) (hx : x≠0) :
    (x &&& (x-1)).toNat=eraseLeast x.toNat := by
  have hn : 0<x.toNat := by
    have hh : x.toNat≠0 := by intro he; apply hx; apply BitVec.eq_of_toNat_eq; simpa using he
    omega
  have hle : (1 : BitVec 32)≤x := by
    simp only [BitVec.le_def]
    change 1≤x.toNat
    omega
  rw [BitVec.toNat_and, BitVec.toNat_sub_of_le hle]
  rfl

/-- Exact integer represented by a bit within one four-byte sieve word. -/
def wordInteger (base bit : Nat) : Nat :=
  base+(bit/8)*30+Gilbreath.Wheel.residue (bit%8)

theorem wordInteger_order : ∀ i j : Fin 32,
    i.val<j.val → wordInteger 0 i.val<wordInteger 0 j.val := by decide

theorem wordInteger_bounds : ∀ i : Fin 32,
    0<wordInteger 0 i.val ∧ wordInteger 0 i.val<120 := by decide

def wordPrimes (base : Nat) (sieve : BitVec 32) : List Nat :=
  (ffsLoop 32 (~~~sieve).toNat).map (wordInteger base)

theorem wordPrimes_count (base : Nat) (sieve : BitVec 32) :
    (wordPrimes base sieve).length=(~~~sieve).cpop.toNat := by
  simp only [wordPrimes, List.length_map, source_word_popcount]

theorem wordPrimes_ordered (base : Nat) (sieve : BitVec 32) :
    (wordPrimes base sieve).Pairwise (·<·) := by
  rw [wordPrimes, List.pairwise_map]
  apply (source_word_exact sieve).2.1.imp_of_mem
  intro a b ha hb hab
  have hba := ((source_word_exact sieve).2.2 a).mp ha
  have hbb := ((source_word_exact sieve).2.2 b).mp hb
  have hh := wordInteger_order ⟨a,hba.1⟩ ⟨b,hbb.1⟩ hab
  change wordInteger 0 a<wordInteger 0 b at hh
  unfold wordInteger at hh ⊢
  omega

theorem wordPrimes_mem (base p : Nat) (sieve : BitVec 32) :
    p∈wordPrimes base sieve ↔ ∃ b, b<32 ∧ sieve.getLsbD b=false ∧ p=wordInteger base b := by
  simp only [wordPrimes, List.mem_map]
  constructor
  · rintro ⟨b,hb,rfl⟩
    have hh := ((source_word_exact sieve).2.2 b).mp hb
    exact ⟨b,hh.1,hh.2,rfl⟩
  · rintro ⟨b,hb,hz,rfl⟩
    exact ⟨b,((source_word_exact sieve).2.2 b).mpr ⟨hb,hz⟩,rfl⟩

def threadPrimes (base : Nat) (sieve : Nat → BitVec 32) : List Nat :=
  (List.range 64).flatMap (fun i => wordPrimes (base+120*i) (sieve i))

theorem prefix_range_sum (c : Nat → Nat) (n : Nat) :
    prefixSum c n=((List.range n).map c).sum := by
  induction n with
  | zero => rfl
  | succ n ih => simp [prefixSum, List.range_succ, ih]

theorem threadPrimes_count (base : Nat) (sieve : Nat → BitVec 32) :
    (threadPrimes base sieve).length=prefixSum (fun i => (~~~(sieve i)).cpop.toNat) 64 := by
  rw [prefix_range_sum]
  simp [threadPrimes, List.length_flatMap, wordPrimes_count]

theorem prefix_bound (c : Nat → Nat) (n bound : Nat) (hc : ∀i, i<n → c i≤bound) :
    prefixSum c n≤n*bound := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
    have hp := ih (by intro i hi; exact hc i (by omega))
    have hh := hc n (by omega)
    rw [prefixSum, Nat.succ_mul]
    omega

theorem threadPrimes_capacity (base : Nat) (sieve : Nat → BitVec 32) :
    (threadPrimes base sieve).length≤2048 := by
  rw [threadPrimes_count]
  exact prefix_bound _ 64 32 (by intro i _; exact BitVec.toNat_cpop_le _)

theorem sourceOffset_u32 (c : Nat → Nat) (tid : Nat) (ht : tid<256)
    (hc : ∀i, i<256 → c i≤2048) :
    sourceOffset c tid<2^32 ∧ sourceOffset c tid+c tid≤524288 := by
  rw [sourceOffset_exact c tid ht]
  have hp := prefix_bound c tid 2048 (by intro i hi; exact hc i (by omega))
  have hh := hc tid ht
  omega

theorem wordPrimes_bounds (base p : Nat) (sieve : BitVec 32) (hp : p∈wordPrimes base sieve) :
    base<p ∧ p<base+120 := by
  obtain ⟨b,hb,_,rfl⟩ := (wordPrimes_mem base p sieve).mp hp
  have hh := wordInteger_bounds ⟨b,hb⟩
  change 0<wordInteger 0 b ∧ wordInteger 0 b<120 at hh
  unfold wordInteger at hh ⊢
  omega

theorem threadPrimes_ordered (base : Nat) (sieve : Nat → BitVec 32) :
    (threadPrimes base sieve).Pairwise (·<·) := by
  rw [threadPrimes, List.pairwise_flatMap]
  refine ⟨by intro i _; exact wordPrimes_ordered _ _, ?_⟩
  have hr : (List.range 64).Pairwise (·<·) := by decide
  apply hr.imp
  intro a b hab x hx y hy
  have hxa := wordPrimes_bounds (base+120*a) x (sieve a) hx
  have hyb := wordPrimes_bounds (base+120*b) y (sieve b) hy
  omega

/-- The `tid==255` publication equals the exact segment count. -/
theorem segment_total_exact (counts : Nat → Nat) :
    sourceOffset counts 255+counts 255=prefixSum counts 256 := by
  rw [sourceOffset_exact _ 255 (by decide)]
  rfl

theorem prefix_congr (a b : Nat → Nat) (n : Nat) (h : ∀i, i<n → a i=b i) :
    prefixSum a n=prefixSum b n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prefixSum, prefixSum, h n (by omega), ih (by intro i hi; exact h i (by omega))]

/-- Source write addresses start at the earlier extracted lists' exact length. -/
theorem source_thread_placement (base : Nat) (sieves : Nat → Nat → BitVec 32)
    (tid : Nat) (ht : tid<256) :
    sourceOffset (fun t => (threadPrimes (base+7680*t) (sieves t)).length) tid =
      primeOffset ((List.range 256).map (fun t => threadPrimes (base+7680*t) (sieves t))) tid := by
  let chunks := (List.range 256).map (fun t => threadPrimes (base+7680*t) (sieves t))
  have hc : chunks.length=256 := by simp [chunks]
  have he : ∀i, i<256 → (chunks[i]!).length=
      (threadPrimes (base+7680*i) (sieves i)).length := by
    intro i hi
    simp [chunks, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rw [sourceOffset_exact _ tid ht, ← prefixSum_primeOffset chunks tid (by omega)]
  apply prefix_congr
  intro i hi
  exact (he i (by omega)).symm

def sourceSegmentLists (base : Nat) (sieves : Nat → Nat → BitVec 32) : List (List Nat) :=
  (List.range 256).map (fun t => threadPrimes (base+7680*t) (sieves t))

def sourceSegmentGaps (base : Nat) (sieves : Nat → Nat → BitVec 32) : List Nat :=
  storedChunks (sourceSegmentLists base sieves)

/-- Bit-loop extraction, exact count scan placement and nonempty-neighbor seam
    writes compose into the segment's consecutive half-gap buffer. -/
theorem sourceSegmentGaps_exact (base : Nat) (sieves : Nat → Nat → BitVec 32) :
    sourceSegmentGaps base sieves=halfGaps (flatten (sourceSegmentLists base sieves)) :=
  storedChunks_exact _

theorem threadPrimes_bounds (base p : Nat) (sieve : Nat → BitVec 32)
    (hp : p∈threadPrimes base sieve) : base<p ∧ p<base+7680 := by
  obtain ⟨i,hi,hp⟩ := List.mem_flatMap.mp hp
  have hii : i<64 := List.mem_range.mp hi
  have hh := wordPrimes_bounds (base+120*i) p (sieve i) hp
  omega

theorem sourceSegmentLists_ordered (base : Nat) (sieves : Nat → Nat → BitVec 32) :
    (flatten (sourceSegmentLists base sieves)).Pairwise (·<·) := by
  have he : ∀chunks : List (List Nat), flatten chunks=chunks.flatten := by
    intro chunks
    induction chunks with
    | nil => rfl
    | cons xs rest ih => simp [flatten, ih]
  rw [he, sourceSegmentLists, ← List.flatMap_def, List.pairwise_flatMap]
  refine ⟨by intro t _; exact threadPrimes_ordered _ _, ?_⟩
  have hr : (List.range 256).Pairwise (·<·) := by decide
  apply hr.imp
  intro a b hab x hx y hy
  have hxa := threadPrimes_bounds (base+7680*a) x (sieves a) hx
  have hyb := threadPrimes_bounds (base+7680*b) y (sieves b) hy
  omega

/-- Every intermediate source shuffle value is bounded, not merely its final sum. -/
theorem shuffleRun_bound (offsets : List Nat) (v : Nat → Nat) (n bound : Nat)
    (hv : ∀i, i<n → v i≤bound) :
    ∀i, i<n → shuffleRun offsets v i≤2^offsets.length*bound := by
  induction offsets generalizing v bound with
  | nil => intro i hi; simpa [shuffleRun] using hv i hi
  | cons off rest ih =>
    have hs : ∀i, i<n → shuffleStep off v i≤2*bound := by
      intro i hi
      unfold shuffleStep
      split
      · have h1 := hv i hi
        have h2 := hv (i-off) (by omega)
        omega
      · have h1 := hv i hi
        omega
    intro i hi
    have hh := ih (shuffleStep off v) (2*bound) hs i hi
    simpa only [shuffleRun, List.foldl_cons, List.length_cons, Nat.pow_succ,
      Nat.mul_assoc] using hh

theorem warp_rounds_u32 (offsets : List Nat) (counts : Nat → Nat)
    (hlen : offsets.length≤5) (hc : ∀i, i<32 → counts i≤2048) :
    ∀i, i<32 → shuffleRun offsets counts i<2^32 := by
  intro i hi
  have hh := shuffleRun_bound offsets counts 32 2048 hc i hi
  have hp : 2^offsets.length≤32 := by
    have := Nat.pow_le_pow_right (n:=2) (by decide : 1≤2) hlen
    exact this
  have hm := Nat.mul_le_mul_right 2048 hp
  omega

theorem totals_rounds_u32 (offsets : List Nat) (totals : Nat → Nat)
    (hlen : offsets.length≤3) (hc : ∀i, i<8 → totals i≤65536) :
    ∀i, i<8 → shuffleRun offsets totals i<2^32 := by
  intro i hi
  have hh := shuffleRun_bound offsets totals 8 65536 hc i hi
  have hp : 2^offsets.length≤8 := by
    have := Nat.pow_le_pow_right (n:=2) (by decide : 1≤2) hlen
    exact this
  have hm := Nat.mul_le_mul_right 65536 hp
  omega

end Gilbreath.Extraction
