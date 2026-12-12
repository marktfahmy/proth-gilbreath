import Conjecture.WheelLaw
import Conjecture.FiniteCheck

namespace Conjecture.Wheel2310

open Obstruction WheelLaw
set_option maxRecDepth 8192

/-- The first five half-gaps lead to 19. The remaining 512 advance by 4620
and repeat. After eight differences the entire rooted row vanishes. -/
def gapCode : Nat := 39286122084156695538603779683308070969543089665788431724762755825740808884005929567225348372065692475626485703059699009883578251081378907283325207246774468834017923598990542532950284209315309392019677068724081675958274170770364383317660987841562579713855880481184556469003184464591228202433776536990409429094028662599354241165719039475049115605289804945542823264920213361972558162163944404154786538654470739482729976465928368047011243633685976672701390669302439785097

/-- Slot zero is least significant in both packed certificate words. -/
def gap (j : Nat) := (gapCode >>> (3*j)) % 8

def col (i : Nat) := if i < 5 then i else 5+(i-5)%512
def base (i : Nat) := gap (col i)
def launch (k : Nat) := 61+512*k
def altered (k i : Nat) : Nat :=
  if i < launch k then base i else if i = launch k then 3
  else if i = launch k+1 then 2 else base (i-1)

private theorem col_lt (i : Nat) : col i < 517 := by
  unfold col; split <;> omega

private theorem col_next (i : Nat) : col (col i+1) = col (i+1) := by
  unfold col; repeat' split
  all_goals omega

private theorem reduce_col (s i : Nat) : d base s i = d base s (col i) := by
  induction s generalizing i with
  | zero =>
    change gap (col i) = gap (col (col i))
    have eq : col (col i) = col i := by
      by_cases early : i<5
      · simp [col,early]
      · simp [col,early]
    rw [eq]
  | succ s ih =>
    change absDiff (d base s i) (d base s (i+1)) = absDiff (d base s (col i)) (d base s (col i+1))
    rw [ih i, ih (i+1), ih (col i+1), col_next]

def finiteRows : Nat → List Nat
  | 0 => List.ofFn (n := 525) fun j => base j.val
  | t+1 => finiteDiff (finiteRows t)

private theorem finite_agrees (t : Nat) : ∀ i, i < (finiteRows t).length →
    (finiteRows t)[i]! = d base t i := by
  induction t with
  | zero =>
    intro i hi
    rw [getElem!_pos (finiteRows 0) i hi]
    simp only [finiteRows, List.getElem_ofFn, d]
  | succ t ih => exact finiteDiff_agrees ih

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- The entire background vanishes after eight folds, including its root. -/
theorem extinction : (∀ s, d base s 0 ≤ 1) ∧ (∀ t i, 8 ≤ t → d base t i = 0) := by
  have table : finiteRows 8 = List.replicate 517 0 := by decide +kernel
  have zero (t i : Nat) (ht : 8 ≤ t) : d base t i = 0 := by
    induction t generalizing i with
    | zero => omega
    | succ t ih =>
      by_cases eq : t+1 = 8
      · rw [eq,reduce_col 8 i]
        have lt : col i < (finiteRows 8).length := by simpa only [table, List.length_replicate] using col_lt i
        rw [←finite_agrees 8 (col i) lt, getElem!_pos (finiteRows 8) (col i) lt]
        apply List.eq_of_mem_replicate (n:=517)
        rw [←table]
        exact List.getElem_mem ..
      · change absDiff (d base t i) (d base t (i+1)) = 0
        rw [ih i (by omega), ih (i+1) (by omega)]; rfl
  refine ⟨fun s => ?_,zero⟩
  by_cases small : s < 8
  · have cert : ∀ t : Fin 8, d base t.val 0 ≤ 1 := by decide
    exact cert ⟨s,small⟩
  · rw [zero s 0 (by omega)]; decide

/-- One diagonal perturbation leaves value two after eight steps. All subsequent
siblings up to the left edge vanish, so its amplitude is preserved exactly. -/
theorem pulse (k : Nat) :
    (∀ s, s < launch k → d (altered k) s 0 ≤ 1) ∧ d (altered k) (launch k) 0 = 2 := by
  have before (t i : Nat) (ht : i+t < launch k) : d (altered k) t i = d base t i :=
    triangle_congr t i (fun j _ hj => by simp [altered, show j < launch k by omega])
  have local8 : d (altered k) 8 (53+512*k) = 2 := by
    rw [← Periodic.shift_row]
    have same : d (fun j => altered k (j+512*k)) 8 53 = d (altered 0) 8 53 := by
      apply triangle_congr
      intro j lo hi
      by_cases prior : j<61
      · have a : j+512*k<launch k := by unfold launch; omega
        have b : j<launch 0 := by unfold launch; omega
        simp only [altered,ite_eq_left a,ite_eq_left b,base]
        congr 1
        unfold col; repeat' split
        all_goals omega
      · have eq : j=61 := by omega
        subst j; simp [altered,launch]
    rw [same]
    decide
  have front (t i : Nat) (ht : 8 ≤ t) (line : i+t=launch k) : d (altered k) t i = 2 := by
    induction t generalizing i with
    | zero => omega
    | succ t ih =>
      by_cases first : t+1=8
      · have place : i=53+512*k := by unfold launch at line; omega
        rw [first,place]; exact local8
      · change absDiff (d (altered k) t i) (d (altered k) t (i+1)) = 2
        rw [before t i (by omega), extinction.2 t i (by omega), ih (i+1) (by omega) (by omega)]
        rfl
  refine ⟨fun s ht => ?_,front _ 0 (by unfold launch; omega) (by omega)⟩
  rw [before s 0 (by omega)]; exact extinction.1 s

/-- Prefix sums of the doubled half-gaps, starting at 3, reduced modulo 2310. -/
def labelCode : Nat := 128859480044971162923487076114902196604678221454244679516261177614134096418996631546738211049047189614929320301917206991378187811744474363477127539996212358460627043523592866228681712980079678891545039386302052750294570627177139314042387822704648049153567703439591335231873641405438117060419063179986829336481681187260893587315768862729775902551296630557055877712398367065118401880393043844606596972279498948299057331622615150529461196171011299113139722934549081855738422486776960910675695306879695235749601511595496310047732020466936568723182430624508025436326321403921704550663136923512720999436791793713610243460935232819613258883484140931710328360039152494757387999995351365040798043549524030315340508354588725447594519618576543292974690049332381720570298114961374896954095416584081513545483660178388512265399223392758364711196760868866536041589280181783430517155339106330354291048119264560080522638655211649613972020738895515339482353973958787976913801668521028020348014843710898211874021488203564105065824087281843746540911106745000739949761910319000686848164491565410746775806308152813976828915847735998571919088447299678016672369037724514268371453632279395518448669348436930451016902789349382996080140872536448594332485381292895259996734324679785674521776654858464811023884218601140223935900422895623872654659687884243357312684313602338469493890886905134872511295029764527144025157755700895911291720472930500736711306072163792054801846383202819424112606316520073908157852971347122982593363050067691960416586547618656095389581848572586535089285017095305494938222420399243962696591438420809651316927621770401298249315704144360624991972733015017893320780409970781809580794385031902461649503713143546542549668996110134329433170839290370280767380481267838705497827595406243942151360754445252097483645143334211849240527210395302925505519333046899791462615419473923

def label (j : Nat) := (labelCode >>> (12*j)) % 4096

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
/-- Inserting 463 modulo 2310 splits the 457-to-467 step into 6 and 4.
After this insertion the walk follows the original wheel points. -/
theorem wheel_walk (k : Nat) :
    (∀ i, Eligible 2310 (liftGap (altered k) i)) ∧
    (∀ i, liftGap (altered k) i < liftGap (altered k) (i+1) ∧
      liftGap (altered k) (i+1) - liftGap (altered k) i ≤ 14) := by
  let p := fun i => liftGap base (i+1)
  have spec : ∀ j : Fin 517, (1 ≤ gap j.val ∧ gap j.val ≤ 7) ∧
      (label (col (j.val+1)) % 2310 = (label j.val % 2310 + 2*gap j.val)%2310) ∧
      (5 ≤ j.val → Nat.gcd (label j.val % 2310) 2310 = 1) := by decide
  have residues (i : Nat) : p i % 2310 = label (col i) % 2310 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      change (p i + 2*base i)%2310 = _
      rw [← Nat.mod_add_mod,ih,←col_next i]
      exact ((spec ⟨_,col_lt i⟩).2.1).symm
  have valid (i : Nat) : Eligible 2310 (p i) := by
    by_cases late : 5≤i
    · right
      rw [Nat.Coprime, Nat.gcd_comm (p i) 2310, Nat.gcd_rec 2310 (p i), residues]
      exact (spec ⟨_,col_lt i⟩).2.2 (by simp [col, Nat.not_lt.mpr late])
    · have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl
      all_goals left; decide
  have atLaunch : col (launch k) = 61 := by
    unfold col launch; split <;> omega
  have original : base (launch k) = 5 := by rw [base,atLaunch]; decide
  have place (i : Nat) : liftGap (altered k) (i+1) =
      if i ≤ launch k then p i else if i=launch k+1 then p (launch k)+6 else p (i-1) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      change liftGap (altered k) (i+1) + 2*altered k i = _
      rw [ih]
      by_cases prior : i < launch k
      · simp only [altered,ite_eq_left prior,ite_eq_left (show i≤launch k by omega),
          ite_eq_left (show i+1≤launch k by omega)]; rfl
      · by_cases eq : i=launch k
        · subst i; simp [altered, show ¬launch k+1 ≤ launch k by omega]
        · by_cases after : i=launch k+1
          · subst i
            simp [altered, show ¬launch k+1 ≤ launch k by omega,
              show ¬launch k+1 < launch k by omega, show ¬launch k+1+1 ≤ launch k by omega]
            change p (launch k) + 6 + 4 = p (launch k) + 2 * base (launch k)
            rw [original]
          · simp only [altered,ite_eq_right prior,ite_eq_right eq,ite_eq_right after,
              ite_eq_right (show ¬ i ≤ launch k by omega),
              ite_eq_right (show ¬ i+1 ≤ launch k by omega),
              ite_eq_right (show i+1 ≠ launch k+1 by omega), Nat.add_sub_cancel]
            obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0); rfl
  constructor
  · intro i; cases i with
    | zero => exact Or.inl (by decide : IsPrime 2)
    | succ i =>
      rw [place]
      split
      · apply valid
      · split
        · right
          rw [Nat.Coprime, Nat.gcd_comm (p (launch k)+6) 2310, Nat.gcd_rec 2310 (p (launch k)+6),
            ←Nat.mod_add_mod, residues, atLaunch]
          decide
        · apply valid
  · intro i; cases i with
    | zero => exact (by decide : 2<3 ∧ 3-2≤14)
    | succ i =>
      have small : 1≤altered k i ∧ altered k i≤7 := by
        unfold altered
        split
        · exact (spec ⟨_,col_lt i⟩).1
        · split
          · decide
          · split
            · decide
            · exact (spec ⟨_,col_lt (i-1)⟩).1
      change _ < liftGap (altered k) (i+1)+2*altered k i ∧
        liftGap (altered k) (i+1)+2*altered k i - _ ≤ 14
      omega

/-- Every delay gives precisely the first bad full row 63+512k with entry 3. -/
theorem delayed_wheel2310 (k : Nat) :
    ∃ a : Nat → Nat, a 0=2 ∧ a 1=3 ∧ (∀ i, Eligible 2310 (a i)) ∧
      (∀ i, a i<a (i+1) ∧ a (i+1)-a i ≤ 14) ∧
      (∀ s, 1 ≤ s → s < 63+512*k → d a s 0=1) ∧ d a (63+512*k) 0=3 := by
  obtain ⟨pre,arrives⟩ := pulse k
  obtain ⟨safe,bad,_⟩ := first_bad_liftGap (altered k) (launch k) pre (by omega)
  exact ⟨_,rfl,rfl,(wheel_walk k).1,(wheel_walk k).2,
    fun s hs hu => safe s hs (by unfold launch; omega),
    by rw [show 63+512*k = launch k+2 by unfold launch; omega,bad,arrives]⟩

/-- Both the Jacobsthal gap and the sharp cap for arbitrarily delayed failure
are fourteen on the fifth primorial. The interval (113,127) witnesses necessity. -/
theorem exact_cap (C : Nat) : jacobsthal 2310=14 ∧ (Delayed 2310 C ↔ 14≤C) := by
  have witness : Delayed 2310 14 := by
    intro N
    obtain ⟨a,ha,hb,eligible,cap,pre,endval⟩ := delayed_wheel2310 N
    exact ⟨a,_,by omega,ha,hb,eligible,cap,pre,by omega⟩
  have law {c : Nat} (hc : Delayed 2310 c) := delayed_cap_lower (by decide : 0<2310)
    (by decide : 30 ∣ 2310) hc
  have gap : ∀ j : Fin 14, 0<j.val → ¬Nat.Coprime (113+j.val) 2310 := by decide
  have lb : 14 ≤ jacobsthal 2310 := by
    obtain ⟨j,pos,hj,unit⟩ := (jacobsthal_spec 2310 (by decide)).1 113
    have bound : 14≤j := Nat.le_of_not_gt (fun small => gap ⟨j,small⟩ pos unit)
    omega
  have eq : jacobsthal 2310=14 := Nat.le_antisymm (Nat.max_le.mp (law witness).1).2 lb
  exact ⟨eq,fun hc => Nat.le_trans lb (Nat.max_le.mp (law hc).1).2,
    fun cap => delayed_projection (Nat.dvd_refl _) cap witness⟩

end Conjecture.Wheel2310
