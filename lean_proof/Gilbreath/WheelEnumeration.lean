import Gilbreath.WheelBarrett

namespace Gilbreath.Wheel

/-- Source state: absolute byte offset and multiplier phase. -/
structure State where
  byte : Nat
  phase : Nat
  deriving DecidableEq, Repr

/-- Exact scalar update after emitting the current byte/bit hit. -/
def scalarStep (pq pc : Nat) (s : State) : State :=
  ⟨s.byte + pq*dq s.phase + carryLut pc s.phase, (s.phase+1)%8⟩

def hit (pc : Nat) (s : State) : Nat := 8*s.byte+bitLut pc s.phase

def scalarRun (pq pc : Nat) : Nat → State → State
  | 0, s => s
  | n+1, s => scalarRun pq pc n (scalarStep pq pc s)

/-- Ordered wheel multiplier by rank; this is not a marking predicate. -/
def multiplier (i : Nat) : Nat := 30*(i/8)+residue (i%8)
def rank (q : Nat) : Nat := 8*(q/30)+toBit (q%30)

theorem residue_mod (w : Nat) : residue (w%8)=residue w := by
  simp [residue, Nat.mod_mod]

theorem multiplier_step (i : Nat) : multiplier (i+1)=multiplier i+dq (i%8) := by
  have hr : i%8<8 := Nat.mod_lt _ (by decide)
  have h : i%8=0 ∨ i%8=1 ∨ i%8=2 ∨ i%8=3 ∨ i%8=4 ∨ i%8=5 ∨ i%8=6 ∨ i%8=7 := by omega
  rcases h with h|h|h|h|h|h|h|h <;>
    simp [multiplier, residue, dq, show (i+1)%8=(i%8+1)%8 by omega, h] <;> omega

theorem multiplier_strict (i : Nat) : multiplier i<multiplier (i+1) := by
  rw [multiplier_step]
  have h : ∀ w : Fin 8, 0<dq w.val := by decide
  have hd : 0<dq (i%8) := h ⟨i%8,Nat.mod_lt _ (by decide)⟩
  omega

theorem multiplier_mono {i j : Nat} (h : i≤j) : multiplier i≤multiplier j := by
  induction j with
  | zero =>
    have hi : i=0 := by omega
    subst i
    exact Nat.le_refl _
  | succ j ih =>
    by_cases hij : i≤j
    · exact Nat.le_trans (ih hij) (Nat.le_of_lt (multiplier_strict j))
    · have hi : i=j+1 := by omega
      subst i
      exact Nat.le_refl _

theorem multiplier_strict_mono {i j : Nat} (h : i<j) : multiplier i<multiplier j :=
  Nat.lt_of_lt_of_le (multiplier_strict i) (multiplier_mono (by omega))

theorem multiplier_eligible (i : Nat) : toBit (multiplier i%30)<8 := by
  have hr := (wheel_finite ⟨i%8,Nat.mod_lt _ (by decide)⟩ ⟨0,by decide⟩).1
  change residue (i%8)<30 at hr
  have hm : multiplier i%30=residue (i%8) := by unfold multiplier; omega
  rw [hm]
  have hh := residue_roundtrip ⟨i%8,Nat.mod_lt _ (by decide)⟩
  change toBit (residue (i%8))=i%8 at hh
  rw [hh]
  omega

theorem multiplier_rank (q : Nat) (hq : toBit (q%30)<8) : multiplier (rank q)=q := by
  have hi := inverse_residue_finite ⟨q%30,Nat.mod_lt _ (by decide)⟩ hq
  change residue (toBit (q%30))=q%30 at hi
  have h1 : rank q/8=q/30 := by unfold rank; omega
  have h2 : rank q%8=toBit (q%30) := by unfold rank; omega
  simp only [multiplier,h1,h2,hi]
  omega

theorem rank_multiplier (i : Nat) : rank (multiplier i)=i := by
  have hr := (wheel_finite ⟨i%8,Nat.mod_lt _ (by decide)⟩ ⟨0,by decide⟩).1
  change residue (i%8)<30 at hr
  have h1 : multiplier i/30=i/8 := by unfold multiplier; omega
  have h2 : multiplier i%30=residue (i%8) := by unfold multiplier; omega
  have hh := residue_roundtrip ⟨i%8,Nat.mod_lt _ (by decide)⟩
  change toBit (residue (i%8))=i%8 at hh
  simp only [rank,h1,h2,hh]
  omega

/-- Canonical source state for a multiplier rank. -/
def stateAt (p i : Nat) : State := ⟨p*multiplier i/30,i%8⟩

/-- Source state decoded value uses the product residue table. -/
def stateValue (pc : Nat) (s : State) : Nat := 30*s.byte+productResidue pc s.phase

theorem stateAt_value (pq : Nat) (pc : Fin 8) (i : Nat) :
    stateValue pc.val (stateAt (30*pq+residue pc.val) i)=
      (30*pq+residue pc.val)*multiplier i := by
  have hr := (wheel_finite pc ⟨0,by decide⟩).1
  have hri := (wheel_finite ⟨i%8,Nat.mod_lt _ (by decide)⟩ ⟨0,by decide⟩).1
  change residue (i%8)<30 at hri
  have hpmod : (30*pq+residue pc.val)%30=residue pc.val := by omega
  have himod : multiplier i%30=residue (i%8) := by unfold multiplier; omega
  have hprod : ((30*pq+residue pc.val)*multiplier i)%30=productResidue pc.val (i%8) := by
    rw [Nat.mul_mod, hpmod, himod]
    rfl
  have he := Nat.mod_add_div ((30*pq+residue pc.val)*multiplier i) 30
  unfold stateValue stateAt
  simp only
  omega

theorem scalarStep_value (pq : Nat) (pc : Fin 8) (s : State) (hs : s.phase<8) :
    stateValue pc.val (scalarStep pq pc.val s)=
      stateValue pc.val s+(30*pq+residue pc.val)*dq s.phase := by
  have hf := (wheel_finite pc ⟨s.phase,hs⟩).2.2.2.2.2
  change productResidue pc.val s.phase+residue pc.val*dq s.phase =
    30*carryLut pc.val s.phase+productResidue pc.val (s.phase+1) at hf
  have hm : productResidue pc.val ((s.phase+1)%8)=productResidue pc.val (s.phase+1) := by
    simp [productResidue,residue]
  unfold stateValue scalarStep
  simp only [hm, Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
  omega

theorem stateValue_injective (pc : Fin 8) (s t : State)
    (hphase : s.phase=t.phase) (hv : stateValue pc.val s=stateValue pc.val t) : s=t := by
  rcases s with ⟨b,w⟩
  rcases t with ⟨c,v⟩
  change w=v at hphase
  subst v
  change 30*b+productResidue pc.val w=30*c+productResidue pc.val w at hv
  have hb : b=c := by omega
  subst c
  rfl

theorem scalarStep_stateAt (pq : Nat) (pc : Fin 8) (i : Nat) :
    scalarStep pq pc.val (stateAt (30*pq+residue pc.val) i)=
      stateAt (30*pq+residue pc.val) (i+1) := by
  apply stateValue_injective pc
  · simp [scalarStep,stateAt]
  · rw [scalarStep_value pq pc _ (Nat.mod_lt _ (by decide)),stateAt_value,stateAt_value,multiplier_step]
    simp [stateAt,Nat.mul_add]

theorem scalarRun_stateAt (pq : Nat) (pc : Fin 8) (fuel i : Nat) :
    scalarRun pq pc.val fuel (stateAt (30*pq+residue pc.val) i)=
      stateAt (30*pq+residue pc.val) (i+fuel) := by
  induction fuel generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [scalarRun,scalarStep_stateAt]
    rw [ih]
    congr 1
    omega

theorem stateAt_byte_mono (p : Nat) {i j : Nat} (hij : i≤j) :
    (stateAt p i).byte≤(stateAt p j).byte := by
  exact Nat.div_le_div_right (Nat.mul_le_mul_left p (multiplier_mono hij))

/-- Source scalar while-loop, with an explicit execution fuel; exits at byte>=finish. -/
def scalarTrace (pq pc finish : Nat) : Nat → State → List Nat
  | 0, _ => []
  | fuel+1, s => if s.byte<finish then
      hit pc s :: scalarTrace pq pc finish fuel (scalarStep pq pc s)
    else []

theorem mem_scalarTrace (pq : Nat) (pc : Fin 8) (finish fuel i h : Nat) :
    h ∈ scalarTrace pq pc.val finish fuel (stateAt (30*pq+residue pc.val) i) ↔
    ∃ k, k<fuel ∧ (stateAt (30*pq+residue pc.val) (i+k)).byte<finish ∧
      h=hit pc.val (stateAt (30*pq+residue pc.val) (i+k)) := by
  induction fuel generalizing i with
  | zero => simp [scalarTrace]
  | succ n ih =>
    simp only [scalarTrace]
    split <;> rename_i hc
    · rw [List.mem_cons,scalarStep_stateAt,ih]
      constructor
      · intro hh
        rcases hh with hh|⟨k,hk,hb,hh⟩
        · exact ⟨0,by omega,by simpa using hc,by simpa using hh⟩
        · refine ⟨k+1,by omega,?_,?_⟩
          · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hb
          · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh
      · rintro ⟨k,hk,hb,hh⟩
        by_cases hz : k=0
        · subst k
          left
          simpa using hh
        · right
          refine ⟨k-1,by omega,?_,?_⟩
          · simpa [show i+1+(k-1)=i+k by omega] using hb
          · simpa [show i+1+(k-1)=i+k by omega] using hh
    · simp only [List.not_mem_nil, false_iff]
      rintro ⟨k,hk,hb,hh⟩
      have hm := stateAt_byte_mono (30*pq+residue pc.val) (show i≤i+k by omega)
      omega

theorem multiplier_injective {i j : Nat} (h : multiplier i=multiplier j) : i=j := by
  have hh := congrArg rank h
  simpa only [rank_multiplier] using hh

def decodeHit (h : Nat) : Nat := 30*(h/8)+residue (h%8)

theorem decode_hit_stateAt (pq : Nat) (pc : Fin 8) (i : Nat) :
    decodeHit (hit pc.val (stateAt (30*pq+residue pc.val) i)) =
      (30*pq+residue pc.val)*multiplier i := by
  have hf := wheel_finite pc ⟨i%8,Nat.mod_lt _ (by decide)⟩
  have hb : bitLut pc.val (i%8)<8 := hf.2.2.1
  have hr : residue (bitLut pc.val (i%8))=productResidue pc.val (i%8) := hf.2.2.2.2.1
  have hdiv : hit pc.val (stateAt (30*pq+residue pc.val) i)/8 =
      (stateAt (30*pq+residue pc.val) i).byte := by
    change (8*((30*pq+residue pc.val)*multiplier i/30)+bitLut pc.val (i%8))/8 =
      (30*pq+residue pc.val)*multiplier i/30
    omega
  have hmod : hit pc.val (stateAt (30*pq+residue pc.val) i)%8=bitLut pc.val (i%8) := by
    change (8*((30*pq+residue pc.val)*multiplier i/30)+bitLut pc.val (i%8))%8=bitLut pc.val (i%8)
    omega
  unfold decodeHit
  rw [hdiv,hmod,hr]
  exact stateAt_value pq pc i

theorem hit_stateAt_injective (pq : Nat) (pc : Fin 8) (hp : 0<30*pq+residue pc.val)
    {i j : Nat} (hh : hit pc.val (stateAt (30*pq+residue pc.val) i)=
      hit pc.val (stateAt (30*pq+residue pc.val) j)) : i=j := by
  have he := congrArg decodeHit hh
  rw [decode_hit_stateAt,decode_hit_stateAt] at he
  apply multiplier_injective
  exact Nat.eq_of_mul_eq_mul_left hp he

theorem rank_bound_of_byte (p i finish : Nat) (hp : 0<p)
    (hb : (stateAt p i).byte<finish) : i<8*finish := by
  have hprod : p*multiplier i<finish*30 := (Nat.div_lt_iff_lt_mul (by decide : 0<30)).mp hb
  have hlo : multiplier i≤p*multiplier i := by
    have hh := Nat.mul_le_mul_right (multiplier i) (show 1≤p by omega)
    simpa only [Nat.one_mul] using hh
  have hbase : 30*(i/8)≤multiplier i := by unfold multiplier; omega
  omega

theorem scalarTrace_nodup (pq : Nat) (pc : Fin 8) (finish fuel i : Nat)
    (hp : 0<30*pq+residue pc.val) :
    (scalarTrace pq pc.val finish fuel (stateAt (30*pq+residue pc.val) i)).Nodup := by
  induction fuel generalizing i with
  | zero => simp [scalarTrace]
  | succ n ih =>
    simp only [scalarTrace]
    split <;> rename_i hc
    · rw [scalarStep_stateAt]
      apply List.nodup_cons.mpr
      constructor
      · intro hm
        rcases (mem_scalarTrace pq pc finish n (i+1) _).mp hm with ⟨k,hk,hb,hh⟩
        have he := hit_stateAt_injective pq pc hp hh
        omega
      · exact ih (i+1)
    · simp

/-- Complete emitted-hit characterization for the guarded scalar loop.
Fuel 8*finish is proved sufficient from the byte bound, not assumed. -/
theorem scalarTrace_complete (pq : Nat) (pc : Fin 8) (finish start h : Nat)
    (hp : 0<30*pq+residue pc.val) :
    h ∈ scalarTrace pq pc.val finish (8*finish) (stateAt (30*pq+residue pc.val) start) ↔
    ∃ j, start≤j ∧ (stateAt (30*pq+residue pc.val) j).byte<finish ∧
      h=hit pc.val (stateAt (30*pq+residue pc.val) j) := by
  rw [mem_scalarTrace]
  constructor
  · rintro ⟨k,hk,hb,hh⟩
    exact ⟨start+k,by omega,hb,hh⟩
  · rintro ⟨j,hj,hb,hh⟩
    have hbound := rank_bound_of_byte (30*pq+residue pc.val) j finish hp hb
    refine ⟨j-start,by omega,?_,?_⟩
    · simpa [Nat.add_sub_of_le hj] using hb
    · simpa [Nat.add_sub_of_le hj] using hh

/-- The execution budget always reaches or passes the stopping byte. -/
theorem scalarTrace_terminates (pq : Nat) (pc : Fin 8) (finish start : Nat)
    (hp : 0<30*pq+residue pc.val) :
    finish≤(scalarRun pq pc.val (8*finish) (stateAt (30*pq+residue pc.val) start)).byte := by
  rw [scalarRun_stateAt]
  by_cases hb : (stateAt (30*pq+residue pc.val) (start+8*finish)).byte<finish
  · have hh := rank_bound_of_byte _ _ _ hp hb
    omega
  · omega

theorem rank_order (start q : Nat) (hq : toBit (q%30)<8)
    (hstart : multiplier start≤q) : start≤rank q := by
  by_cases hh : start≤rank q
  · exact hh
  · have hlt := multiplier_strict_mono (show rank q<start by omega)
    rw [multiplier_rank q hq] at hlt
    omega

/-- The trace's decoded set is exactly the eligible multiples, derived from
source iteration rather than supplied as a correctness hypothesis. -/
theorem scalarTrace_values_complete (pq : Nat) (pc : Fin 8) (finish start x : Nat)
    (hp : 0<30*pq+residue pc.val) :
    x ∈ (scalarTrace pq pc.val finish (8*finish)
      (stateAt (30*pq+residue pc.val) start)).map decodeHit ↔
    ∃ q, toBit (q%30)<8 ∧ multiplier start≤q ∧
      x=(30*pq+residue pc.val)*q ∧ x<30*finish := by
  constructor
  · intro hm
    rcases List.mem_map.mp hm with ⟨h,hh,hx⟩
    rcases (scalarTrace_complete pq pc finish start h hp).mp hh with ⟨j,hj,hb,he⟩
    subst h
    have hval := decode_hit_stateAt pq pc j
    refine ⟨multiplier j,multiplier_eligible j,multiplier_mono hj,?_,?_⟩
    · omega
    · have hbound := (Nat.div_lt_iff_lt_mul (by decide : 0<30)).mp hb
      rw [hval] at hx
      omega
  · rintro ⟨q,hq,hstart,hx,hbound⟩
    have hj := rank_order start q hq hstart
    have hval := multiplier_rank q hq
    have hb : (stateAt (30*pq+residue pc.val) (rank q)).byte<finish := by
      unfold stateAt
      simp only [hval]
      exact (Nat.div_lt_iff_lt_mul (by decide : 0<30)).mpr (by omega)
    apply List.mem_map.mpr
    refine ⟨hit pc.val (stateAt (30*pq+residue pc.val) (rank q)),?_,?_⟩
    · exact (scalarTrace_complete pq pc finish start _ hp).mpr ⟨rank q,hj,hb,rfl⟩
    · rw [decode_hit_stateAt,hval]
      exact hx.symm

/-- Initial rank produced by the source quotient and threshold search. -/
def startRank (p L : Nat) : Nat :=
  let q := max ((L+p-1)/p) p
  8*(q/30)+selectPhase (q%30)

theorem multiplier_startRank (p L : Nat) :
    multiplier (startRank p L)=adjust (max ((L+p-1)/p) p) := by
  have hs := (selectPhase_finite ⟨(max ((L+p-1)/p) p)%30,Nat.mod_lt _ (by decide)⟩).1
  change selectPhase ((max ((L+p-1)/p) p)%30)<8 at hs
  have hdiv : startRank p L/8=(max ((L+p-1)/p) p)/30 := by dsimp only [startRank]; omega
  have hmod : startRank p L%8=selectPhase ((max ((L+p-1)/p) p)%30) := by dsimp only [startRank]; omega
  simp only [multiplier,hdiv,hmod,adjust]
  omega

def initialState (p L : Nat) : State := ⟨initBarrett p L/8,initBarrett p L%8⟩

theorem initialState_eq_stateAt (p L : Nat) (hp : 71≤p) (hpmax : p≤1000004096)
    (hL : L≤1000000020000000000) : initialState p L=stateAt p (startRank p L) := by
  have he := initializer_decode p L hp hpmax hL
  have hs := (selectPhase_finite ⟨(max ((L+p-1)/p) p)%30,Nat.mod_lt _ (by decide)⟩).1
  change selectPhase ((max ((L+p-1)/p) p)%30)<8 at hs
  have hmod : startRank p L%8=selectPhase ((max ((L+p-1)/p) p)%30) := by dsimp only [startRank]; omega
  unfold initialState stateAt
  simp only [multiplier_startRank,hmod,he.1,he.2]

/-- The actual initialized scalar loop marks exactly eligible products in [L,30*finish),
with the p^2 cutoff. This theorem derives completeness from recursive execution. -/
theorem initializedTrace_complete (pq : Nat) (pc : Fin 8) (L finish x : Nat)
    (hp : 71≤30*pq+residue pc.val) (hpmax : 30*pq+residue pc.val≤1000004096)
    (hL : L≤1000000020000000000) :
    x ∈ (scalarTrace pq pc.val finish (8*finish)
      (initialState (30*pq+residue pc.val) L)).map decodeHit ↔
    ∃ q, toBit (q%30)<8 ∧ x=(30*pq+residue pc.val)*q ∧
      L≤x ∧ (30*pq+residue pc.val)*(30*pq+residue pc.val)≤x ∧ x<30*finish := by
  let p := 30*pq+residue pc.val
  have hp0 : 0<p := by dsimp [p]; omega
  rw [initialState_eq_stateAt p L hp hpmax hL]
  rw [scalarTrace_values_complete pq pc finish (startRank p L) x hp0]
  rw [multiplier_startRank]
  have hlo := init_product_lower p L hp0
  constructor
  · rintro ⟨q,hq,hstart,hx,hbound⟩
    have hmul := Nat.mul_le_mul_left p hstart
    refine ⟨q,hq,hx,?_,?_,hbound⟩
    · simpa only [hx] using (Nat.le_trans hlo.1 hmul)
    · simpa only [hx] using (Nat.le_trans hlo.2 hmul)
  · rintro ⟨q,hq,hx,hLow,hSquare,hbound⟩
    have hSquare' : p*p≤p*q := by simpa only [hx] using hSquare
    have hLow' : L≤p*q := by simpa only [hx] using hLow
    have hqp : p≤q := Nat.le_of_mul_le_mul_left hSquare' hp0
    have hleast := init_product_least p L q hp0 hqp hLow' hq
    have hstart := Nat.le_of_mul_le_mul_left hleast hp0
    exact ⟨q,hq,hstart,hx,hbound⟩

theorem scalarStep_positive (pq pc : Nat) (s : State) (hpq : 0<pq) (hs : s.phase<8) :
    s.byte<(scalarStep pq pc s).byte := by
  have hd : ∀ w : Fin 8, 1≤dq w.val := by decide
  have hd' : 1≤dq s.phase := hd ⟨s.phase,hs⟩
  have hm := Nat.mul_le_mul (show 1≤pq by omega) hd'
  change s.byte<s.byte+pq*dq s.phase+carryLut pc s.phase
  omega

/-- State progress is strict at every source scalar marking step for the actual primes. -/
theorem scalarRun_positive (pq : Nat) (pc : Fin 8) (i n : Nat) (hpq : 0<pq) :
    (stateAt (30*pq+residue pc.val) i).byte+n ≤
      (scalarRun pq pc.val n (stateAt (30*pq+residue pc.val) i)).byte := by
  induction n generalizing i with
  | zero => simp [scalarRun]
  | succ n ih =>
    simp only [scalarRun]
    have hs := scalarStep_positive pq pc.val (stateAt (30*pq+residue pc.val) i) hpq (Nat.mod_lt _ (by decide))
    rw [scalarStep_stateAt] at hs ⊢
    have hh := ih (i+1)
    omega

theorem scalarTrace_stopped (pq : Nat) (pc : Fin 8) (finish fuel i : Nat)
    (hb : finish≤(stateAt (30*pq+residue pc.val) i).byte) :
    scalarTrace pq pc.val finish fuel (stateAt (30*pq+residue pc.val) i)=[] := by
  cases fuel with
  | zero => rfl
  | succ n =>
    have hh : ¬ (stateAt (30*pq+residue pc.val) i).byte<finish := by omega
    simp only [scalarTrace,hh,ite_false]

/-- Splitting execution fuel never changes the ordered trace, including early exits. -/
theorem scalarTrace_split (pq : Nat) (pc : Fin 8) (finish a b i : Nat) :
    scalarTrace pq pc.val finish (a+b) (stateAt (30*pq+residue pc.val) i)=
      scalarTrace pq pc.val finish a (stateAt (30*pq+residue pc.val) i) ++
      scalarTrace pq pc.val finish b (stateAt (30*pq+residue pc.val) (i+a)) := by
  induction a generalizing i with
  | zero => simp [scalarTrace]
  | succ a ih =>
    rw [show a+1+b=(a+b)+1 by omega]
    simp only [scalarTrace]
    split <;> rename_i hc
    · rw [scalarStep_stateAt,ih]
      simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    · have hm := stateAt_byte_mono (30*pq+residue pc.val) (show i≤i+(a+1) by omega)
      rw [scalarTrace_stopped pq pc finish b (i+(a+1)) (by omega)]
      rfl

theorem decodeHit_injective {h k : Nat} (he : decodeHit h=decodeHit k) : h=k := by
  have hrh := (wheel_finite ⟨h%8,Nat.mod_lt _ (by decide)⟩ ⟨0,by decide⟩).1
  have hrk := (wheel_finite ⟨k%8,Nat.mod_lt _ (by decide)⟩ ⟨0,by decide⟩).1
  change residue (h%8)<30 at hrh
  change residue (k%8)<30 at hrk
  unfold decodeHit at he
  have hd : h/8=k/8 := by omega
  have hr : residue (h%8)=residue (k%8) := by omega
  have hb := congrArg toBit hr
  have hbh := residue_roundtrip ⟨h%8,Nat.mod_lt _ (by decide)⟩
  have hbk := residue_roundtrip ⟨k%8,Nat.mod_lt _ (by decide)⟩
  change toBit (residue (h%8))=h%8 at hbh
  change toBit (residue (k%8))=k%8 at hbk
  rw [hbh,hbk] at hb
  omega

end Gilbreath.Wheel
