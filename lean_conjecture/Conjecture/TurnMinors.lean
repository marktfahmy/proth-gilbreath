import Conjecture.TurnBalance

namespace Conjecture.TurnMinors
open TurnSpan TurnCode TurnDistance RootLyapunov

-- At column x, clear all lower rows using the first one.
def pivot (V : Nat → Vec) (i x : Nat) : Nat → Vec :=
  fun j => if V j x%2=1 then add (V i) (V j) else V j

theorem clear {V i x} (hit : V i x % 2 = 1) (j : Nat) :
    pivot V i x j x%2=0 := by
  unfold pivot add
  split <;> (try simp only) <;> omega

theorem transform (V : Nat → Vec) (i x : Nat) (l : List Nat) :
    (∀ u, total (pivot V i x) l u%2=total V l u%2) ∨
    (∀ u, total (pivot V i x) l u%2=total V (i::l) u%2) := by
  induction l with
  | nil => exact Or.inl (fun u => rfl)
  | cons j l ih =>
    by_cases bit : V j x%2=1
    · rcases ih with eq|eq
      · right
        intro u
        specialize eq u
        simp only [total,pivot,bit,ite_true,add] at eq ⊢
        omega
      · left
        intro u
        specialize eq u
        simp only [total,pivot,bit,ite_true,add] at eq ⊢
        omega
    · rcases ih with eq|eq
      · left
        intro u
        specialize eq u
        simp only [total,pivot,bit,ite_false,add] at eq ⊢
        omega
      · right
        intro u
        specialize eq u
        simp only [total,pivot,bit,ite_false,add] at eq ⊢
        omega

theorem inherit_code {B E V i js} (code : Strong B E V (i::js)) (x : Nat) :
    Strong B E (pivot V i x) js := by
  intro l sub ne
  have h (f g : Vec) (eq : ∀ u, f u%2=g u%2) :
      diff B f (fun _ => 0) = diff B g (fun _ => 0) := by
    simp only [diff,Nat.add_zero,funext eq]
  rcases transform V i x l with eq|eq
  · rw [h _ _ eq]
    exact code l (sub.cons i) ne
  · rw [h _ _ eq]
    exact code _ (sub.cons_cons i) (by simp)

-- Each leaf is a tuple of columns with a triangular elimination certificate.
inductive Minor (B : Nat) : (Nat → Vec) → List Nat → List Nat → Prop where
  | nil (V : Nat → Vec) : Minor B V [] []
  | step {i x js xs V} (fit : x<B) (one : V i x%2=1)
      (tail : Minor B (pivot V i x) js xs) : Minor B V (i::js) (x::xs)

theorem Minor.used {B V js xs} (h : Minor B V js xs) {x} (mem : x∈xs) :
    x<B ∧ ∃ j, V j x%2=1 := by
  induction h with
  | nil => simp at mem
  | @step i y js ys V fit one tail ih =>
    rcases List.mem_cons.mp mem with eq|inside
    · subst y; exact ⟨fit,i,one⟩
    obtain ⟨u,j,o⟩ := ih inside
    refine ⟨u,?_⟩
    by_cases d : V i x%2=1
    · exact ⟨i,d⟩
    · exact ⟨j,by unfold pivot add at o; split at o <;> (try simp only at o) <;> omega⟩

theorem Minor.shape {B V js xs} (h : Minor B V js xs) :
    xs.Nodup ∧ xs.length=js.length := by
  induction h with
  | nil => simp
  | @step i y js ys V fit one tail ih =>
    have no : y∉ys := by
      intro h
      obtain ⟨_,j,o⟩ := tail.used h
      have := clear one j
      omega
    simp [no,ih]

-- Count the leaves directly, without a division by the permutation factor.
def count (B : Nat) : List Nat → (Nat → Vec) → Nat
  | [], _ => 1
  | i::js, V => sumRange (fun x => if V i x%2=1 then count B js (pivot V i x) else 0) 0 B

theorem weight {B E V i js} (code : Strong B E V (i::js)) :
    E < sumRange (fun x => V i x%2) 0 B := by
  have hi := code [i] (List.singleton_sublist.mpr (by simp)) (by simp)
  simpa [diff,total,add] using hi

theorem many {B E V js} (code : Strong B E V js) :
    (E+1)^js.length ≤ count B js V := by
  induction js generalizing V with
  | nil => simp [count]
  | cons i js ih =>
    have h (n : Nat) : sumRange (fun x => V i x%2) 0 n * (E+1)^js.length ≤
        sumRange (fun x => if V i x%2=1 then count B js (pivot V i x) else 0) 0 n := by
      induction n with
      | zero => simp [sumRange]
      | succ n hh =>
        simp only [sumRange,Nat.zero_add,Nat.add_mul]
        apply Nat.add_le_add hh
        split
        next e => rw [e,Nat.one_mul]; exact ih (inherit_code code n)
        next e => rw [show V i n%2=0 by omega,Nat.zero_mul]; exact Nat.le_refl _
    rw [List.length_cons,Nat.pow_succ,Nat.mul_comm,count]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (weight code)) (h B)


private theorem supportList (f : Vec) (B : Nat) :
    let l := (List.range B).filter (fun i => f i%2 == 1)
    l.length = sumRange (fun i => f i%2) 0 B := by
  induction B with
  | zero => rfl
  | succ B ih =>
    dsimp only at ih ⊢
    rw [List.range_succ,List.filter_append,List.length_append,ih,sumRange,Nat.zero_add]
    by_cases e : f B%2=1
    · simp [e]
    · simp [show f B%2=0 by omega]

theorem avoid {B E V js} (code : Strong B E V js) (bad : List Nat)
    (small : bad.length≤E) : ∃ xs, Minor B V js xs ∧ ∀ x∈xs, x∉bad := by
  induction js generalizing V with
  | nil => exact ⟨[],.nil _,by simp⟩
  | cons i js ih =>
    let l := (List.range B).filter (fun x => V i x%2 == 1)
    have outside : ∃ x∈l, x∉bad := by
      apply Classical.byContradiction
      intro no
      have sub : l ⊆ bad := by
        intro x h
        exact Classical.byContradiction fun e => no ⟨x,h,e⟩
      have nd : l.Nodup := List.nodup_range.filter _
      have len := nd.length_le_of_subset sub
      have size : l.length = sumRange (fun x => V i x%2) 0 B := supportList _ _
      have g := weight code
      omega
    obtain ⟨x,h,e⟩ := outside
    obtain ⟨fit,one⟩ := List.mem_filter.mp h
    obtain ⟨xs,tail,ok⟩ := ih (inherit_code code x)
    refine ⟨x::xs,.step (List.mem_range.mp fit) (by simpa using one) tail,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with f|f
    · exact f ▸ e
    · exact ok y f

theorem packing {B E V js} (code : Strong B E V js) (n : Nat)
    (size : (n-1)*js.length≤E) :
    ∃ l : List (List Nat), l.length=n ∧ (∀ xs∈l, Minor B V js xs) ∧
      l.flatten.length=n*js.length ∧ l.flatten.Nodup := by
  induction n with
  | zero => exact ⟨[],by simp⟩
  | succ n ih =>
    have h : n*js.length≤E := by simpa using size
    obtain ⟨l,len,all,used,nd⟩ := ih (Nat.le_trans
      (Nat.mul_le_mul_right _ (Nat.sub_le n 1)) h)
    obtain ⟨xs,m,clean⟩ := avoid code l.flatten (by omega)
    refine ⟨xs::l,by simp [len],?_,?_,?_⟩
    · intro ys mem
      rcases List.mem_cons.mp mem with eq|prev
      · exact eq ▸ m
      · exact all _ prev
    · rw [List.flatten_cons,List.length_append,m.shape.2,used,Nat.succ_mul,Nat.add_comm]
    · rw [List.flatten_cons,List.nodup_append]
      exact ⟨m.shape.1,nd,by intro x hx y hy eq; exact clean x hx (eq ▸ hy)⟩

end Conjecture.TurnMinors
