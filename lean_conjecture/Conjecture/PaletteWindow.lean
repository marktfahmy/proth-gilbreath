import Conjecture.PrimeCensus

namespace Conjecture.PaletteWindow

open BlockFibers PrimeCensus

private theorem prime_mono {a b : Nat} (hab : a ≤ b) : nthPrime a ≤ nthPrime b := by
  rcases Nat.lt_or_eq_of_le hab with h | rfl
  · exact Nat.le_of_lt (nthPrime_strict h)
  · exact Nat.le_refl _

private theorem telescope (n F : Nat) :
    ((List.range F).map (fun j => nthPrime (n+j+1)-nthPrime (n+j))).sum =
      nthPrime (n+F)-nthPrime n := by
  induction F with
  | zero => simp
  | succ F ih =>
    simp only [List.range_succ,List.map_append,List.map_singleton,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero]
    rw [ih]
    have a := prime_mono (show n≤n+F by omega)
    have b := prime_mono (show n+F≤n+(F+1) by omega)
    rw [show n+F+1=n+(F+1) by omega]
    omega

private theorem sum_add (xs : List Nat) (f g : Nat → Nat) :
    (xs.map (fun j => f j+g j)).sum = (xs.map f).sum+(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons j xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

/-- Overlapping intervals of width k, among F+1 consecutive starts, counted
with their full prime spans. Each gap contributes at most k times. -/
theorem overlap_span_sum (n F k : Nat) :
    ((List.range (F+1)).map (fun j => nthPrime (n+j+k)-nthPrime (n+j))).sum ≤
      k*(nthPrime (n+F+k)-nthPrime n) := by
  induction k with
  | zero =>
    simp only [Nat.add_zero,Nat.sub_self,Nat.zero_mul,Nat.le_zero]
    apply List.sum_eq_zero_iff_forall_eq_nat.mpr
    intro a ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
    rfl
  | succ k ih =>
    have eq : (fun j => nthPrime (n+j+(k+1))-nthPrime (n+j)) =
      fun j => (nthPrime (n+j+k)-nthPrime (n+j))+
        (nthPrime (n+k+j+1)-nthPrime (n+k+j)) := by
      funext j
      rw [show n+k+j=n+j+k by omega,show n+j+(k+1)=n+j+k+1 by omega]
      have a := prime_mono (show n+j≤n+j+k by omega)
      have b := prime_mono (show n+j+k≤n+j+k+1 by omega)
      omega
    rw [eq,sum_add,telescope]
    have m := prime_mono (show n+F+k≤n+F+(k+1) by omega)
    have l := prime_mono (show n≤n+k by omega)
    have b : nthPrime (n+F+k)-nthPrime n ≤ nthPrime (n+F+(k+1))-nthPrime n := by omega
    have c := Nat.mul_le_mul_left k b
    rw [show n+k+(F+1)=n+F+(k+1) by omega]
    simp only [Nat.succ_mul]
    omega

private theorem count_long (xs : List Nat) (f : Nat → Nat) (H : Nat) :
    (xs.filter fun j => decide (H < f j)).length*H ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons j xs ih =>
    by_cases a : H < f j
    · simp only [List.filter_cons,decide_eq_true a,ite_true,List.length_cons,List.map_cons,List.sum_cons,Nat.succ_mul]
      omega
    · simp only [List.filter_cons,decide_eq_false a,Bool.false_eq_true,ite_false,List.map_cons,List.sum_cons]
      omega

/-- Finite census for a contiguous row palette whose needed primes lie in
one physical interval. Short starts are counted by the canonical prime tuple
census. Long starts are bounded by the overlap sum. -/
theorem palette_window_census (n L r m B H T X Y : Nat)
    (hm : 1≤m) (hmL : m≤L)
    (palette : List Nat) (budget : palette.length≤B)
    (row : ∀ j, j<L → h r (n+j)∈palette)
    (left : X≤nthPrime (n+1)) (right : nthPrime (n+1+(L+r))<X+Y)
    (tuples : ∀ j, j<L-m+1 →
      nthPrime (n+j+1+(r+m))-nthPrime (n+j+1)≤2*H →
      (primeTranslations X Y (primeWord (n+j) (r+m))).length≤T) :
    (L-m+1)*(2*H) ≤ (2*H)*(binomial H r*(2^r*B)^m)*T+(r+m)*Y := by
  let F := L-m
  let k := r+m
  let sp := fun j => nthPrime (n+j+1+k)-nthPrime (n+j+1)
  let good := (List.range (F+1)).filter fun j => decide (sp j≤2*H)
  let bad := (List.range (F+1)).filter fun j => decide (2*H<sp j)
  let starts := good.map (n+·)
  have key (j : Nat) (hj : j∈good) : j<F+1 ∧ sp j≤2*H := by
    obtain ⟨h1,h2⟩ := List.mem_filter.mp hj
    exact ⟨List.mem_range.mp h1,of_decide_eq_true h2⟩
  have distinct : starts.Nodup := by
    apply (List.Nodup.sublist (List.filter_sublist ..) List.nodup_range).map
    intro a b ne eq
    omega
  have census := prime_window_census X Y r m B H T starts (fun _ _ => palette) distinct
    (fun _ _ _ => budget)
    (by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      have a := (key j hj).1
      constructor
      · exact Nat.le_trans left (prime_mono (by omega))
      · exact Nat.lt_of_le_of_lt (prime_mono (by dsimp [F] at a; omega)) right)
    (by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      have a := (key j hj).2
      have b := prime_mono (show n+j+1+r≤n+j+1+k by dsimp [k]; omega)
      dsimp [sp] at a
      omega)
    (by
      intro i hi t ht
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      rw [Nat.add_assoc]
      exact row (j+t) (by have := (key j hj).1; dsimp [F] at this; omega))
    (by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      exact tuples j (key j hj).1 (key j hj).2)
  have cover (xs : List Nat) :
      (xs.filter fun j => decide (sp j≤2*H)).length+
      (xs.filter fun j => decide (2*H<sp j)).length=xs.length := by
    induction xs with
    | nil => simp
    | cons j xs ih =>
      by_cases a : sp j≤2*H
      · have b : ¬ 2*H<sp j := by omega
        simp only [List.filter_cons,decide_eq_true a,decide_eq_false b,ite_true,Bool.false_eq_true,ite_false,List.length_cons]
        omega
      · have b : 2*H<sp j := by omega
        simp only [List.filter_cons,decide_eq_false a,decide_eq_true b,ite_true,Bool.false_eq_true,ite_false,List.length_cons]
        omega
  have lengths : good.length+bad.length=F+1 := by
    simpa [good,bad] using cover (List.range (F+1))
  have marked := count_long (List.range (F+1)) sp (2*H)
  change bad.length*(2*H) ≤ _ at marked
  have overlap := overlap_span_sum (n+1) F k
  have eq : (fun j => nthPrime (n+1+j+k)-nthPrime (n+1+j))=sp := by
    funext j
    simp only [sp]
    rw [show n+1+j=n+j+1 by omega]
  rw [eq] at overlap
  have edge : nthPrime (n+1+F+k)-nthPrime (n+1)≤Y := by
    have e : n+1+F+k=n+1+(L+r) := by dsimp [F,k]; omega
    rw [e]
    omega
  have marked' := Nat.le_trans marked (Nat.le_trans overlap (Nat.mul_le_mul_left k edge))
  have census' : good.length≤binomial H r*(2^r*B)^m*T := by
    simpa [starts] using census
  have c := Nat.mul_le_mul_left (2*H) census'
  have e := congrArg ((2*H)*·) lengths
  rw [Nat.mul_add] at e
  rw [Nat.mul_comm (2*H) (F+1),Nat.mul_comm (2*H) bad.length] at e
  dsimp [F,k] at e marked'
  rw [← Nat.mul_assoc] at c
  omega

end Conjecture.PaletteWindow
