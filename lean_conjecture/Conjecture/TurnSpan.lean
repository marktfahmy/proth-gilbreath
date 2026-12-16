import Conjecture.TurnProjection

namespace Conjecture.TurnSpan

abbrev Vec := Nat → Nat
def add (x y : Vec) : Vec := fun i => x i + y i
def Same (B : Nat) (x y : Vec) : Prop := ∀ i, i<B → x i%2=y i%2

def codes : List Vec → List Vec
  | [] => [fun _ => 0]
  | g::gs => codes gs ++ (codes gs).map (add g)

theorem card (gs : List Vec) : (codes gs).length=2^gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [codes,List.length_append,List.length_map,ih,List.length_cons,Nat.pow_succ,Nat.mul_two]

def Gen (B : Nat) (gs : List Vec) (x : Vec) := ∃ y ∈ codes gs, Same B x y

theorem zero (B : Nat) (gs : List Vec) (x : Vec) (hx : ∀ i, i<B → x i%2=0) :
    Gen B gs x := by
  refine ⟨fun _ => 0,?_,hx⟩
  induction gs with
  | nil => simp [codes]
  | cons g gs ih => exact List.mem_append_left _ ih

theorem Gen.eqv {B gs x y} (gen : Gen B gs x) (he : Same B x y) : Gen B gs y := by
  obtain ⟨z,h,h'⟩ := gen
  exact ⟨z,h,fun i hi => (he i hi).symm.trans (h' i hi)⟩

theorem Gen.weaken {B gs x} (gen : Gen B gs x) (g : Vec) : Gen B (g::gs) x := by
  obtain ⟨z,h,h'⟩ := gen
  exact ⟨z,List.mem_append_left _ h,h'⟩

theorem Gen.includeHead {B gs x} (gen : Gen B gs x) (g : Vec) :
    Gen B (g::gs) (add g x) := by
  obtain ⟨z,h,h'⟩ := gen
  refine ⟨add g z,List.mem_append_right _ (List.mem_map.mpr ⟨z,h,rfl⟩),?_⟩
  intro i hi
  have := h' i hi
  unfold add
  omega

theorem peel {B gs g x} (gen : Gen B (g::gs) x) :
    Gen B gs x ∨ Gen B gs (add g x) := by
  obtain ⟨z,h,h'⟩ := gen
  rw [codes,List.mem_append,List.mem_map] at h
  rcases h with mem|⟨z,h,rfl⟩
  · exact Or.inl ⟨z,mem,h'⟩
  · refine Or.inr ⟨z,h,?_⟩
    intro i hi
    have := h' i hi
    unfold add at *
    omega

theorem Gen.xor {B gs x y} (hx : Gen B gs x) (hy : Gen B gs y) :
    Gen B gs (add x y) := by
  induction gs generalizing x y with
  | nil =>
    obtain ⟨u,hu,h⟩ := hx
    obtain ⟨v,hv,e⟩ := hy
    simp [codes] at hu hv
    subst u v
    apply zero
    intro i hi
    have := h i hi
    have := e i hi
    unfold add
    omega
  | cons g gs ih =>
    rcases peel hx with a|a <;> rcases peel hy with b|b
    · exact (ih a b).weaken _
    · exact ((ih a b).includeHead _).eqv (by intro i _; unfold add; omega)
    · exact ((ih a b).includeHead _).eqv (by intro i _; unfold add; omega)
    · exact ((ih a b).weaken g).eqv (by intro i _; unfold add; omega)

theorem member {B gs g} (h : g∈gs) : Gen B gs g := by
  induction gs with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e|e
    · subst x
      exact ((zero B xs (fun _ => 0) (by simp)).includeHead g).eqv (by intro i _; simp [add])
    · exact (ih e).weaken _

theorem Gen.extend {B gs x} (gen : Gen B gs x) (l : List Vec)
    (h : ∀ g, g∈gs → g∈l) : Gen B l x := by
  induction gs generalizing x with
  | nil =>
    obtain ⟨y,e,s⟩ := gen
    simp [codes] at e
    subst y
    exact zero B l x s
  | cons g gs ih =>
    have f := fun a (e : a∈gs) => h a (List.mem_cons_of_mem g e)
    rcases peel gen with e|e
    · exact ih e f
    · exact ((ih e f).xor (member (h g (by simp)))).eqv (by intro i _; unfold add; omega)

def restrictRow (a : Vec) (r x : Nat) : Vec := fun j => d a r (x+j)

-- A dyadic sample advances by the XOR of two consecutive whole blocks.
theorem jump (a : Vec) (r w x : Nat) :
    Same (2^w) (restrictRow a (r+2^w) x)
      (add (restrictRow a r x) (restrictRow a r (x+2^w))) := by
  intro i _
  unfold restrictRow add
  rw [frobenius_jump,Nat.add_right_comm x i (2^w),← Nat.add_mod]

-- Independently of the direction of propagation, any two known members
-- of a binary difference relation determine a third in the same space.
theorem recover {B gs a b c} (h : Same B c (add a b)) (g : Gen B gs c) :
    Gen B gs a ↔ Gen B gs b := by
  constructor
  · intro e
    refine (g.xor e).eqv ?_
    intro i hi
    have := h i hi
    unfold add at *
    omega
  · intro e
    refine (g.xor e).eqv ?_
    intro i hi
    have := h i hi
    unfold add at *
    omega

def spike (j : Nat) : Vec := fun i => if i=j then 1 else 0

theorem coordinates (B : Nat) (js : List Nat) (x : Vec)
    (h : ∀ i, i<B → x i%2=1 → i∈js) : Gen B (js.map spike) x := by
  induction js generalizing x with
  | nil =>
    apply zero
    intro i hi
    have := h i hi
    simp at this
    omega
  | cons j js ih =>
    rw [List.map_cons]
    by_cases e : x j%2=1
    · have g : Gen B (js.map spike) (add (spike j) x) := by
        apply ih
        intro i hi nz
        unfold add spike at nz
        split at nz
        · subst i; omega
        · next ne => exact (List.mem_cons.mp (h i hi (by omega))).resolve_left ne
      exact (g.includeHead _).eqv (by intro i _; unfold add; omega)
    · apply Gen.weaken
      apply ih
      intro i hi nz
      exact (List.mem_cons.mp (h i hi nz)).resolve_left (by intro h; subst i; omega)

end Conjecture.TurnSpan
