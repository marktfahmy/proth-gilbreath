import Conjecture.BlockFibers

namespace Conjecture.SparseForecast
open BlockFibers

-- The list at a given prefix may contain tests at several depths.
abbrev Test := List Nat × List Nat

def inputs : List Test → List Nat
  | [] => []
  | (cs, ys)::ts => preimages cs ys ++ inputs ts

def bill : List Test → Nat
  | [] => 0
  | (cs,ys)::ts => 2^cs.length * ys.length + bill ts

theorem endpoint_union (ts : List Test) :
    (inputs ts).length ≤ bill ts ∧
    ∀ x, x ∈ inputs ts ↔ ∃ z ∈ ts, endpointFold z.1 x ∈ z.2 := by
  induction ts with
  | nil => simp [inputs,bill]
  | cons t ts ih =>
    rcases t with ⟨cs,ys⟩
    have b := preimages_spec cs ys
    constructor
    · rw [inputs,List.length_append,bill]
      exact Nat.add_le_add b.2 ih.1
    · intro x
      simp only [inputs,List.mem_append,List.mem_cons,b.1,ih.2]
      constructor
      · rintro (h | ⟨z,hz,h⟩)
        · exact ⟨(cs,ys),Or.inl rfl,h⟩
        · exact ⟨z,Or.inr hz,h⟩
      · rintro ⟨z,hz,h⟩
        rcases hz with rfl|hz
        · exact Or.inl h
        · exact Or.inr ⟨z,hz,h⟩

def options (f : List Nat → List Test) (M : Nat) (p : List Nat) (hit : Bool) :=
  if hit then inputs (f p) else List.range M

def family (f : List Nat → List Test) (M : Nat) : List Bool → List Nat → List (List Nat)
  | [], p => [p]
  | b::bs, p => (options f M p b).flatMap (fun x => family f M bs (p++[x]))

def hits : List Bool → Nat
  | [] => 0
  | b::bs => (if b then 1 else 0) + hits bs

theorem hits_le (bs : List Bool) : hits bs ≤ bs.length := by
  induction bs with
  | nil => simp [hits]
  | cons b bs ih => cases b <;> simp [hits] <;> omega

private theorem flat {α β : Type} (xs : List α) (g : α → List β) (B : Nat)
    (cap : ∀ x, (g x).length ≤ B) : (xs.flatMap g).length ≤ xs.length*B := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    have h := cap y
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem family_bound (f : List Nat → List Test) (M K : Nat) (bs : List Bool) (p : List Nat)
    (cap : ∀ p, bill (f p) ≤ K) :
    (family f M bs p).length ≤ K^hits bs * M^(bs.length - hits bs) := by
  induction bs generalizing p with
  | nil => simp [family,hits]
  | cons b bs ih =>
    rw [family]
    apply Nat.le_trans (flat (options f M p b) (fun x => family f M bs (p++[x])) _ (fun x => ih (p++[x])))
    cases b with
    | true =>
      have bound := Nat.le_trans (endpoint_union (f p)).1 (cap p)
      simp only [options,ite_true,hits,List.length_cons]
      refine Nat.le_trans (Nat.mul_le_mul_right _ bound) ?_
      rw [Nat.add_comm 1, Nat.pow_succ, Nat.mul_comm _ K,Nat.mul_assoc,Nat.add_sub_add_right]
      exact Nat.le_refl _
    | false =>
      have eq : bs.length+1 - hits bs = (bs.length-hits bs)+1 := by
        have := hits_le bs
        omega
      simp only [options,Bool.false_eq_true,ite_false,List.length_range,hits,
        List.length_cons,Nat.zero_add,eq,Nat.pow_succ]
      rw [Nat.mul_comm M, Nat.mul_assoc]
      exact Nat.le_refl _

def fits (f : List Nat → List Test) (M : Nat) : List Bool → List Nat → List Nat → Prop
  | [], _, xs => xs = []
  | b::bs, p, x::xs =>
    (if b then ∃ z ∈ f p, endpointFold z.1 x ∈ z.2 else x < M) ∧
    fits f M bs (p++[x]) xs
  | _::_, _, [] => False

theorem covered (f : List Nat → List Test) (M : Nat) (bs : List Bool) (p xs : List Nat)
    (h : fits f M bs p xs) : p++xs ∈ family f M bs p := by
  induction bs generalizing p xs with
  | nil => simp [fits] at h; simp [h,family]
  | cons b bs ih =>
    cases xs with
    | nil => simp [fits] at h
    | cons x xs =>
      rw [fits] at h
      rw [family]
      apply List.mem_flatMap.mpr
      refine ⟨x,?_,?_⟩
      · have a := h.1
        cases b <;> simp [options,(endpoint_union _).2] at a ⊢ <;> exact a
      · have e := ih (p++[x]) xs h.2
        simpa using e

end Conjecture.SparseForecast
