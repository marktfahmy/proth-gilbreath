import Gilbreath.BaseSieve
import Gilbreath.RootCorrection

namespace Gilbreath.CpuInterval
open Gilbreath.Problem Gilbreath.CpuSieve Gilbreath.BaseSieve

def oddLow (L : Nat) : Nat :=
  let lo:=if L<3 then 3 else L
  if lo%2=0 then lo+1 else lo

def oddHigh (H : Nat) : Nat := if (H-1)%2=1 then H-1 else H-2

theorem oddLow_spec (L : Nat) :
    3≤oddLow L ∧ L≤oddLow L ∧ (oddLow L)%2=1 ∧
    ∀ n, 3≤n → L≤n → n%2=1 → oddLow L≤n := by
  unfold oddLow
  split <;> dsimp only <;> split <;>
    refine ⟨by omega,by omega,by omega,?_⟩ <;> intro n hn hl ho <;> omega

theorem oddHigh_spec (H : Nat) (hH:3≤H) :
    oddHigh H<H ∧ (oddHigh H)%2=1 ∧
    ∀ n, n<H → n%2=1 → n≤oddHigh H := by
  unfold oddHigh
  split <;> refine ⟨by omega,by omega,?_⟩ <;> intro n hn ho <;> omega

theorem takeWhile_le_mem (ps : List Nat) (hs:ps.Pairwise (·<·)) (bound n : Nat) :
    n∈ps.takeWhile (fun p=>decide (p≤bound)) ↔ n∈ps ∧ n≤bound := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.pairwise_cons] at hs
    by_cases hp:p≤bound
    · simp only [List.takeWhile,decide_eq_true hp,List.mem_cons]
      rw [ih hs.2]
      constructor
      · rintro (he | ⟨hm,hn⟩)
        · subst n; exact ⟨Or.inl rfl,hp⟩
        · exact ⟨Or.inr hm,hn⟩
      · rintro ⟨he|hm,hn⟩
        · exact Or.inl he
        · exact Or.inr ⟨hm,hn⟩
    · simp only [List.takeWhile,decide_eq_false hp,List.not_mem_nil]
      constructor
      · exact False.elim
      · rintro ⟨hm,hn⟩
        rcases List.mem_cons.mp hm with he|hm
        · subst n; omega
        · have hh:=hs.1 n hm; omega

theorem generated_tail_mem (root B p : Nat) (hB:2≤B) (hr:B<(root+1)*(root+1)) :
    p∈(generate root B).tail ↔ Prime p ∧ 2<p ∧ p≤B := by
  simp only [generate,show ¬B<2 by omega,↓reduceIte,List.singleton_append,List.tail_cons]
  rw [chunks_mem root B (B+1) 3 p (by decide) (by decide) hr]
  constructor
  · rintro ⟨hp,_,hl,_,hb⟩; exact ⟨hp,by omega,hb⟩
  · rintro ⟨hp,hl,hb⟩
    refine ⟨hp,prime_gt_two_odd hp hl,by omega,?_,hb⟩
    unfold chunkSpan; omega

/-- Source loop starts at base_primes[1] and stops at p>root. -/
def activePrimes (base : List Nat) (root : Nat) : List Nat :=
  base.tail.takeWhile (fun p=>decide (p≤root))

theorem activePrimes_mem (smallRoot B root p : Nat) (hB:2≤B)
    (hr:B<(smallRoot+1)*(smallRoot+1)) (hcover:root≤B) :
    p∈activePrimes (generate smallRoot B) root ↔ Prime p ∧ 2<p ∧ p≤root := by
  unfold activePrimes
  rw [takeWhile_le_mem _ (generate_sorted smallRoot B hr).tail,
    generated_tail_mem smallRoot B p hB hr]
  constructor
  · rintro ⟨⟨hp,hp2,_⟩,hb⟩; exact ⟨hp,hp2,hb⟩
  · rintro ⟨hp,hp2,hb⟩; exact ⟨⟨hp,hp2,by omega⟩,hb⟩

/-- Projection onto the output vector after the source base-coverage guard.
    Memory bit representation and its integer bounds are distinct lemmas. -/
def intervalOutput (base : List Nat) (root L H : Nat) : List Nat :=
  if H≤2 ∨ L≥H then [] else
    let initial:=if L≤2 then [2] else []
    let lo:=oddLow L
    let hi:=oddHigh H
    if lo≥H ∨ lo>hi then initial else
      initial ++ extract lo (chunkLength lo hi)
        (markPrimes lo (chunkLength lo hi) (activePrimes base root) (fun _=>false))

theorem oddOutput_mem (smallRoot B root lo hi n : Nat) (hB:2≤B)
    (hsmall:B<(smallRoot+1)*(smallRoot+1)) (hcover:root≤B)
    (hlo:lo%2=1) (hlo3:3≤lo) (hl:lo≤hi) (hr:hi<(root+1)*(root+1)) :
    n∈extract lo (chunkLength lo hi)
      (markPrimes lo (chunkLength lo hi) (activePrimes (generate smallRoot B) root)
        (fun _=>false)) ↔ Prime n ∧ n%2=1 ∧ lo≤n ∧ n≤hi := by
  rw [extract_exact lo (chunkLength lo hi) hlo hlo3
    (activePrimes (generate smallRoot B) root)
    (by
      intro p hp
      have hh:=(activePrimes_mem smallRoot B root p hB hsmall hcover).mp hp
      exact ⟨hh.1,hh.2.1⟩)
    (by
      intro p hp ho hs
      apply (activePrimes_mem smallRoot B root p hB hsmall hcover).mpr
      have h2:=hp.1
      have hsodd:(p*p)%2=1 := by simp [Nat.mul_mod,ho]
      have hsq:p*p≤hi := by unfold chunkLength at hs; omega
      refine ⟨hp,by omega,?_⟩
      by_cases h:p≤root
      · exact h
      · have hm:=Nat.mul_le_mul (by omega:root+1≤p) (by omega:root+1≤p)
        omega)]
  simp only [List.mem_map,List.mem_filter,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨i,⟨hi',hp⟩,he⟩
    subst n
    refine ⟨hp,by omega,by omega,?_⟩
    unfold chunkLength at hi'; omega
  · rintro ⟨hp,ho,hl',hh⟩
    have he:lo+2*((n-lo)/2)=n := by omega
    exact ⟨(n-lo)/2,⟨by unfold chunkLength; omega,by simpa [he] using hp⟩,he⟩

theorem intervalOutput_mem (smallRoot B root L H n : Nat) (hB:2≤B)
    (hsmall:B<(smallRoot+1)*(smallRoot+1)) (hcover:root≤B)
    (hr:H≤(root+1)*(root+1)) :
    n∈intervalOutput (generate smallRoot B) root L H ↔ Prime n ∧ L≤n ∧ n<H := by
  have hlo:=oddLow_spec L
  unfold intervalOutput
  split
  · rename_i he
    simp only [List.not_mem_nil]
    constructor
    · exact False.elim
    · rintro ⟨hp,hl,hh⟩; have h2:=hp.1; omega
  · rename_i he
    dsimp only
    have hH:3≤H := by omega
    have hhi:=oddHigh_spec H hH
    split
    · rename_i hn
      by_cases hL:L≤2
      · simp only [hL,↓reduceIte,List.mem_singleton]
        constructor
        · intro h; subst n; exact ⟨by decide,hL,by omega⟩
        · rintro ⟨hp,hl,hh⟩
          by_cases h:n=2
          · exact h
          · have h2:=hp.1
            have ho:=prime_gt_two_odd hp (by omega)
            have hlow:=hlo.2.2.2 n (by omega) hl ho
            have hhigh:=hhi.2.2 n hh ho
            omega
      · simp only [hL,↓reduceIte,List.not_mem_nil]
        constructor
        · exact False.elim
        · rintro ⟨hp,hl,hh⟩
          have ho:=prime_gt_two_odd hp (by omega)
          have hlow:=hlo.2.2.2 n (by omega) hl ho
          have hhigh:=hhi.2.2 n hh ho
          omega
    · rename_i hn
      rw [List.mem_append,oddOutput_mem smallRoot B root (oddLow L) (oddHigh H) n
        hB hsmall hcover hlo.2.2.1 hlo.1 (by omega) (by omega)]
      by_cases hL:L≤2
      · simp only [hL,↓reduceIte,List.mem_singleton]
        constructor
        · rintro (h | ⟨hp,_,hl,hh⟩)
          · subst n; exact ⟨by decide,hL,by omega⟩
          · exact ⟨hp,by omega,by omega⟩
        · rintro ⟨hp,hl,hh⟩
          by_cases h:n=2
          · exact Or.inl h
          · have h2:=hp.1
            have ho:=prime_gt_two_odd hp (by omega)
            exact Or.inr ⟨hp,ho,hlo.2.2.2 n (by omega) hl ho,hhi.2.2 n hh ho⟩
      · simp only [hL,↓reduceIte,List.not_mem_nil,false_or]
        constructor
        · rintro ⟨hp,_,hl,hh⟩; exact ⟨hp,by omega,by omega⟩
        · rintro ⟨hp,hl,hh⟩
          have ho:=prime_gt_two_odd hp (by omega)
          exact ⟨hp,ho,hlo.2.2.2 n (by omega) hl ho,hhi.2.2 n hh ho⟩

theorem intervalOutput_sorted (base : List Nat) (root L H : Nat) :
    (intervalOutput base root L H).Pairwise (·<·) := by
  have hlo:=oddLow_spec L
  unfold intervalOutput
  split
  · simp
  · dsimp only
    split
    · split <;> simp
    · by_cases hL:L≤2
      · simp only [hL,↓reduceIte,List.singleton_append,List.pairwise_cons]
        refine ⟨?_,extract_sorted _ _ _⟩
        intro n hn
        simp only [extract,List.mem_map] at hn
        obtain ⟨i,_,he⟩:=hn
        omega
      · simp only [hL,↓reduceIte,List.nil_append]
        exact extract_sorted _ _ _

theorem intervalOutput_initial_exact (smallRoot B root H : Nat) (hB:2≤B)
    (hsmall:B<(smallRoot+1)*(smallRoot+1)) (hcover:root≤B)
    (hr:H≤(root+1)*(root+1)) :
    intervalOutput (generate smallRoot B) root 2 H=primesBelow H := by
  have hs:=intervalOutput_sorted (generate smallRoot B) root 2 H
  have ht:=primesBelow_ordered H
  have hn : (intervalOutput (generate smallRoot B) root 2 H).Nodup :=
    hs.imp (by intro a b h; omega)
  have hm : (primesBelow H).Nodup := ht.imp (by intro a b h; omega)
  apply List.Perm.eq_of_pairwise (fun a b _ _ h₁ h₂=>by omega) hs ht
  apply (List.perm_ext_iff_of_nodup hn hm).mpr
  intro n
  rw [intervalOutput_mem smallRoot B root 2 H n hB hsmall hcover hr,mem_primesBelow]
  constructor
  · rintro ⟨hp,_,hh⟩; exact ⟨hh,hp⟩
  · rintro ⟨hh,hp⟩; exact ⟨hp,hp.1,hh⟩

end Gilbreath.CpuInterval
