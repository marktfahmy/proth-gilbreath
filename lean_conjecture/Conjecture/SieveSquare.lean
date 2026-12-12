import Conjecture.PrimeCensus

namespace Conjecture.SieveSquare

/-- Each modulus in a test must divide at least one translated offset. -/
def hit (offsets moduli : List Nat) (x : Nat) : Bool :=
  moduli.all fun q => offsets.any fun h => decide (q ∣ x+h)

abbrev Term := List Nat × Int

def weightSum {α : Type} : List α → (α → Int) → Int
  | [], _ => 0
  | a::as, f => f a + weightSum as f

/-- Sum an integer-valued function over the half-open interval [a,a+L). -/
def scan (f : Nat → Int) (a : Nat) : Nat → Int
  | 0 => 0
  | L+1 => scan f a L + f (a+L)

def bit (b : Bool) : Int := if b then 1 else 0

def residueCount (offsets moduli : List Nat) : Int :=
  scan (fun x => bit (hit offsets moduli x)) 0 moduli.prod

def primeAt (offsets : List Nat) (x : Nat) : Bool :=
  offsets.all (fun h => decide (IsPrime (x+h)))

def primeCount (offsets : List Nat) (a L : Nat) : Int :=
  scan (fun x => bit (primeAt offsets x)) a L

private theorem scan_add (f : Nat → Int) (a u v : Nat) :
    scan f a (u+v) = scan f a u + scan f (a+u) v := by
  induction v with
  | zero => simp [scan]
  | succ v ih =>
    change scan f a (u+v)+f (a+(u+v)) = scan f a u + (scan f (a+u) v + f (a+u+v))
    rw [ih,Nat.add_assoc,Int.add_assoc]

private theorem span_eq (f : Nat → Int) (q : Nat) (period : ∀ x, f (x+q)=f x) (a : Nat) :
    scan f a q = scan f 0 q := by
  induction a with
  | zero => rfl
  | succ a ih =>
    have left := scan_add f a 1 q
    have right := scan_add f a q 1
    rw [Nat.add_comm 1 q] at left
    rw [right] at left
    simp only [scan,Nat.add_zero,Int.zero_add,period] at left
    omega

private theorem scan_mono_length (f : Nat → Int) (good : ∀ x, 0 ≤ f x) (a u v : Nat)
    (le : u≤v) : scan f a u ≤ scan f a v := by
  induction v with
  | zero => simp [show u=0 by omega]
  | succ v ih =>
    by_cases eq : u=v+1
    · simp [eq]
    · have e := ih (by omega)
      have g := good (a+v)
      rw [scan]
      omega

private theorem period_error (f : Nat → Int) (q a L : Nat) (pos : 0<q)
    (good : ∀ x, 0≤f x) (period : ∀ x, f (x+q)=f x) :
    ∃ e : Int, 0≤e ∧ e≤scan f 0 q ∧
      scan f a L = (L/q : Nat)*scan f 0 q+e := by
  have full (n : Nat) : scan f a (q*n)=(n:Int)*scan f 0 q := by
    induction n with
    | zero => simp [scan]
    | succ n ih =>
      rw [Nat.mul_succ,scan_add,ih,span_eq f q period (a+q*n)]
      simp [Int.add_mul]
  let base := a+q*(L/q)
  let e := scan f base (L%q)
  have lo := scan_mono_length f good base 0 (L%q) (by omega)
  have hi := scan_mono_length f good base (L%q) q (Nat.le_of_lt (Nat.mod_lt _ pos))
  rw [span_eq f q period base] at hi
  refine ⟨e,lo,hi,?_⟩
  have decomp : q*(L/q) + L%q = L := by rw [Nat.add_comm,Nat.mod_add_div]
  conv => lhs; rw [←decomp,scan_add,full]

private theorem hit_period (offsets moduli : List Nat) (x : Nat) :
    hit offsets moduli (x+moduli.prod)=hit offsets moduli x := by
  have divides {q : Nat} (mem : q∈moduli) : q∣moduli.prod := by
    induction moduli with
    | nil => simp at mem
    | cons hd tl ih =>
      rcases List.mem_cons.mp mem with rfl|h
      · exact Nat.dvd_mul_right _ _
      · exact Nat.dvd_mul_right_of_dvd (ih h) hd |> fun e => by simpa [Nat.mul_comm] using e
  apply Bool.eq_iff_iff.mpr
  simp only [hit,List.all_eq_true,List.any_eq_true,decide_eq_true_eq]
  constructor
  · intro h q mem
    obtain ⟨z,hz,dv⟩ := h q mem
    exact ⟨z,hz,(Nat.dvd_add_iff_left (divides mem)).mpr (by simpa [Nat.add_right_comm] using dv)⟩
  · intro h q mem
    obtain ⟨z,hz,dv⟩ := h q mem
    exact ⟨z,hz,by simpa [Nat.add_right_comm] using Nat.dvd_add dv (divides mem)⟩

private theorem prod_pos (qs : List Nat) (positive : ∀ q∈qs, 0<q) : 0<qs.prod := by
  induction qs with
  | nil => decide
  | cons q qs ih =>
    exact Nat.mul_pos (positive q (by simp)) (ih (fun t ht => positive t (by simp [ht])))

/-- Each complete period has its full residue count. The remaining piece
contributes between zero and that same count, also for repeated moduli. -/
theorem translated_residue_count (offsets moduli : List Nat) (a L : Nat)
    (positive : ∀ q∈moduli, 0<q) :
    ∃ e : Int, 0≤e ∧ e≤residueCount offsets moduli ∧
      scan (fun x => bit (hit offsets moduli x)) a L =
        (L/moduli.prod : Nat)*residueCount offsets moduli+e :=
  period_error _ _ _ _ (prod_pos moduli positive) (fun x => by
    unfold bit; split <;> decide) (fun x => congrArg bit (hit_period offsets moduli x))

private theorem sum_zero {α : Type} (s : List α) :
    weightSum s (fun _ => 0) = 0 := by induction s <;> simp [weightSum, *]

private theorem sum_agree {α : Type} {u v : α → Int} (s : List α)
    (eq : ∀ t∈s, u t=v t) : weightSum s u=weightSum s v := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    rw [weightSum,weightSum,eq x (by simp),ih (fun t ht => eq t (by simp [ht]))]

private theorem sum_le {α : Type} {u v : α → Int} (s : List α)
    (le : ∀ t∈s, u t≤v t) : weightSum s u≤weightSum s v := by
  induction s with
  | nil => exact Int.le_refl _
  | cons x s ih =>
    exact Int.add_le_add (le x (by simp)) (ih (fun t ht => le t (by simp [ht])))

private theorem sum_add {α : Type} (s : List α) (u v : α → Int) :
    weightSum s u + weightSum s v = weightSum s (fun t => u t + v t) := by
  induction s with
  | nil => simp [weightSum]
  | cons x s ih =>
    simp only [weightSum]
    rw [←ih]
    omega

private theorem sum_scale {α : Type} (s : List α) (c : Int) (u : α → Int) :
    c*weightSum s u=weightSum s (fun t => c*u t) := by
  induction s <;> simp [weightSum,Int.mul_add, *]

private theorem scan_scale (c : Int) (f : Nat → Int) (a L : Nat) :
    c*scan f a L = scan (fun x => c*f x) a L := by
  induction L <;> simp [scan,Int.mul_add, *]

private theorem scan_sum {α : Type} (s : List α) (f : Nat → α → Int) (a L : Nat) :
    scan (fun x => weightSum s (f x)) a L = weightSum s (fun t => scan (fun x => f x t) a L) := by
  induction L with
  | zero => exact (sum_zero s).symm
  | succ L ih =>
    rw [scan,ih,sum_add]
    rfl

private theorem scan_le (f g : Nat → Int) (a L : Nat)
    (le : ∀ x, a≤x → f x≤g x) : scan f a L ≤ scan g a L := by
  induction L with
  | zero => exact Int.le_refl _
  | succ L ih => exact Int.add_le_add ih (le (a+L) (by omega))

def weightedValue (offsets : List Nat) (s : List Term) (x : Nat) : Int :=
  weightSum s (fun t => t.2 * bit (hit offsets t.1 x))

private theorem point_square (offsets : List Nat) (s : List Term) (x : Nat) :
    weightedValue offsets s x * weightedValue offsets s x =
    weightSum s (fun t => weightSum s (fun u =>
      (t.2*u.2)*bit (hit offsets (t.1++u.1) x))) := by
  let f : Term → Int := fun t => t.2*bit (hit offsets t.1 x)
  change weightSum s f * weightSum s f = _
  rw [sum_scale]
  apply sum_agree
  intro t _
  rw [Int.mul_comm,sum_scale]
  apply sum_agree
  intro u _
  simp only [f,hit,List.all_append]
  cases t.1.all (fun q => offsets.any (fun h => decide (q∣x+h))) <;>
    cases u.1.all (fun q => offsets.any (fun h => decide (q∣x+h))) <;> simp [bit]

/-- Exact geometric expansion of the Selberg square, allowing signed weights
and repeated supports. Common tests ask for the union of their local conditions. -/
theorem square_expansion (offsets : List Nat) (s : List Term) (a L : Nat) :
    scan (fun x => weightedValue offsets s x * weightedValue offsets s x) a L =
    weightSum s (fun t => weightSum s (fun u => (t.2*u.2)*
      scan (fun x => bit (hit offsets (t.1++u.1) x)) a L)) := by
  simp only [point_square]
  rw [scan_sum]
  apply sum_agree
  intro t _
  rw [scan_sum]
  apply sum_agree
  intro u _
  exact (scan_scale _ _ _ _).symm

/-- A nonempty test has a small modulus at which a true prime tuple cannot
be hit. All moduli are positive for residue counting. -/
def smallTests (a : Nat) (s : List Term) : Prop :=
  ∀ t∈s, t.1≠[] ∧ ∀ p∈t.1, 2≤p ∧ p<a

def support (normal : Int) (s : List Term) : List Term := ([],normal)::s

private theorem prime_square (offsets : List Nat) {s : List Term} {a x : Nat}
    (hx : a≤x) (terms : smallTests a s) (normal : Int) :
    normal*normal * bit (primeAt offsets x) ≤
      weightedValue offsets (support normal s) x * weightedValue offsets (support normal s) x := by
  by_cases prime : primeAt offsets x = true
  · have vanish : weightSum s (fun t => t.2 * bit (hit offsets t.1 x))=0 := by
      rw [←sum_zero s]
      apply sum_agree
      intro t ht
      have small := terms t ht
      have no : hit offsets t.1 x = false := by
        apply Bool.eq_false_iff.mpr
        intro all
        cases ls : t.1 with
        | nil => exact small.1 ls
        | cons p ps =>
          have mem : p∈t.1 := by simp [ls]
          have bounds := small.2 p mem
          have h := List.all_eq_true.mp all p mem
          obtain ⟨z,hz,div⟩ := List.any_eq_true.mp h
          have pr := of_decide_eq_true (List.all_eq_true.mp prime z hz)
          have either := pr.2 p (of_decide_eq_true div)
          omega
      simp [no,bit]
    simp [weightedValue,support,weightSum,hit,bit,prime] at vanish ⊢
    grind
  · have nonneg := Int.sq_nonneg (weightedValue offsets (support normal s) x)
    simpa [bit,Bool.eq_false_iff.mpr prime,Int.pow_succ] using nonneg

def pairBound (offsets : List Nat) (L : Nat) (t u : Term) : Int :=
  let qs := t.1++u.1
  let v := residueCount offsets qs
  let c := t.2*u.2
  c*((L/qs.prod : Nat)*v) + (c.natAbs:Int)*v

/-- Finite arithmetic upper sieve for translates of prime tuples. The empty
test has weight normal. Each other test has a small modulus. The pair bound
uses the exact local residue count, complete periods and an absolute remainder. -/
theorem prime_tuple_square_majorant (offsets : List Nat) (s : List Term) (a L : Nat)
    (normal : Int) (terms : smallTests a s) :
    normal*normal * primeCount offsets a L ≤
      weightSum (support normal s) (fun t =>
        weightSum (support normal s) (fun u => pairBound offsets L t u)) := by
  let w := support normal s
  have pos (t : Term) (ht : t∈w) : ∀ p∈t.1, 0<p := by
    rcases List.mem_cons.mp ht with eq|other
    · subst t; simp
    · intro p hp; have := (terms t other).2 p hp; omega
  unfold primeCount
  rw [scan_scale]
  refine Int.le_trans (scan_le _ _ a L (fun x hx => prime_square offsets hx terms normal)) ?_
  rw [square_expansion]
  apply sum_le
  intro t ht
  apply sum_le
  intro u hu
  let qs := t.1++u.1
  let c := t.2*u.2
  obtain ⟨e,lo,hi,split⟩ := translated_residue_count offsets qs a L (fun p hp => by
    rcases List.mem_append.mp hp with h|h
    · exact pos t ht p h
    · exact pos u hu p h)
  change c*scan (fun x => bit (hit offsets qs x)) a L ≤
    c*((L/qs.prod : Nat)*residueCount offsets qs) + (c.natAbs:Int)*residueCount offsets qs
  rw [split,Int.mul_add]
  apply Int.add_le_add_left
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_right Int.le_natAbs lo)
    (Int.mul_le_mul_of_nonneg_left hi (by omega))

/-- Offsets of primes required by a word of positive half-gaps. -/
def wordOffsets (word : List Nat) : List Nat :=
  (List.range (word.length+1)).map (fun t => 2*(word.take t).sum)

private theorem interval_filter (P : Nat → Bool) (a L : Nat) :
    scan (fun x => bit (P x)) a L = (((((List.range L).map (a+·)).filter P).length : Nat) : Int) := by
  induction L with
  | zero => simp [scan]
  | succ L ih =>
    rw [scan,List.range_succ,List.map_append,List.filter_append,List.length_append,
      Int.natCast_add,ih]
    cases e : P (a+L) <;> simp [bit,e]

/-- Apply the signed upper sieve directly to the finite translation counts
from the difference-row fiber bound on canonical prime gaps. -/
theorem prime_word_square_majorant (word : List Nat) (s : List Term) (a L : Nat)
    (normal : Int) (terms : smallTests a s) :
    normal*normal * (PrimeCensus.primeTranslations a L word).length ≤
      weightSum (support normal s) (fun t =>
        weightSum (support normal s) (fun u => pairBound (wordOffsets word) L t u)) := by
  apply Int.le_trans _ (prime_tuple_square_majorant (wordOffsets word) s a L normal terms)
  apply Int.le_of_eq
  unfold primeCount
  rw [interval_filter]
  have eq : primeAt (wordOffsets word) = fun x =>
      (List.range (word.length+1)).all fun t => decide (IsPrime (x+2*(word.take t).sum)) := by
    funext x
    simp [primeAt,wordOffsets,List.all_map,Function.comp_def]
  rw [eq]
  rfl

end Conjecture.SieveSquare
