import Conjecture.ShallowPrimes
import Conjecture.Admissibility

namespace Conjecture.ColorGraft

open Admissibility Obstruction ShallowPrimes

/-- The two shifted integers must have disjoint prescribed prime colors. -/
def Survives (col : Nat → Bool) (D x : Nat) : Prop :=
  (∀ q, IsPrime q → q ∣ x → col q = true) ∧
  (∀ q, IsPrime q → q ∣ x+D → col q = false)

def graftPrefix (m i : Nat) : Nat := liftGap (quadGap m) (i+1)

/-- The restrictions on a color disappear above an explicit finite bound.
The shift is chosen for the whole prefix, with its two supports disjoint. -/
theorem quadratic_prefix_palette (m : Nat) :
    ∃ D bound : Nat, 0<D ∧ 2 ∣ D ∧
      ∃ red blue : Nat → Prop,
        (∀ q, red q → q ≤ bound ∧ ¬blue q) ∧
        (∀ q, blue q → q ≤ bound) ∧
        (∀ col : Nat → Bool, (∀ q, red q → col q = true) →
          (∀ q, blue q → col q = false) →
          ∀ i, i≤m+1 → Survives col D (graftPrefix m i)) := by
  let f := graftPrefix m
  have had : AdmissibleTail f := quadGap_admissible m
  let B := 3+(m+2)*(m+3)
  have size (i : Nat) (hi : i≤m+1) : 0<f i ∧ f i≤B := by
    change 0<liftGap (quadGap m) (i+1) ∧ liftGap (quadGap m) (i+1)≤B
    rw [quadGap_lift]
    have hle : (if i≤m then i else i+1)≤m+2 := by split <;> omega
    have h := Nat.mul_le_mul hle (Nat.succ_le_succ hle)
    change (if i≤m then i else i+1)*((if i≤m then i else i+1)+1) ≤ (m+2)*(m+3) at h
    dsimp [quad,B]; omega
  have odd (i : Nat) : f i % 2 = 1 := by
    induction i with
    | zero => change 3%2=1; decide
    | succ i ih =>
      change (f i + 2*quadGap m i)%2=1
      simpa [Nat.add_mod] using ih
  let Want (q D : Nat) : Prop :=
    if q=2 then 2 ∣ D else ∀ i, ¬q ∣ f i+D
  have crt : ∀ b : Nat, ∃ D, 0<D ∧ ∀ q, IsPrime q → q≤b → Want q D := by
    intro b
    induction b with
    | zero => exact ⟨2,by decide,fun q hp h => by have := hp.1; omega⟩
    | succ b ih =>
      obtain ⟨D,hD,old⟩ := ih
      by_cases hp : IsPrime (b+1)
      · let p := b+1
        have hu : ¬p ∣ euclidProduct b := by
          have aux (j : Nat) (hj : j<p) : Nat.Coprime p (euclidProduct j) := by
            induction j with
            | zero => exact Nat.gcd_one_right _
            | succ j h =>
              have hco : Nat.Coprime p (j+1) := by
                rcases hp.2 (Nat.gcd p (j+1)) (Nat.gcd_dvd_left ..) with one|eq
                · exact one
                · have hd : p ∣ j+1 := by change Nat.gcd p (j+1) = p at eq; rw [←eq]; exact Nat.gcd_dvd_right ..
                  have := Nat.le_of_dvd (by omega : 0<j+1) hd
                  omega
              exact hco.mul_right (h (by omega))
          have cp := aux b (Nat.lt_succ_self _)
          intro hd
          have g := Nat.dvd_gcd (Nat.dvd_refl p) hd
          rw [cp.gcd_eq_one] at g
          have := Nat.le_of_dvd (by decide : 0<1) g
          have := hp.1; dsimp [p] at *; omega
        obtain ⟨c,hc,miss⟩ := had p hp
        let target := if p=2 then 0 else c
        obtain ⟨j,_,hit⟩ := prime_grid_hit (D+target) (euclidProduct b) p 0 hp hu (by have := hp.1; omega)
        let T := D+j*euclidProduct b
        have goodNew : Want p T := by
          have div : p ∣ T+target := Nat.dvd_of_mod_eq_zero (by
            rw [show T+target=(D+target)+j*euclidProduct b by dsimp [T]; omega]
            exact hit)
          by_cases eq : p=2
          · simpa [Want,eq,target] using div
          · simp only [Want,ite_eq_right eq]
            intro i hi
            have d2 : p ∣ T+c := by simpa [target,eq] using div
            obtain ⟨l,hl⟩ := hi
            obtain ⟨k,hk⟩ := d2
            apply miss i
            rw [← Nat.mod_eq_of_lt hc]
            apply Nat.mod_eq_mod_iff.mpr
            refine ⟨k,l,?_⟩
            rw [Nat.mul_comm k p, Nat.mul_comm l p]; omega
        refine ⟨T,by dsimp [T]; omega,?_⟩
        intro q hq hqb
        by_cases he : q=p
        · exact he ▸ goodNew
        · have hsmall : q≤b := by dsimp [p] at he; omega
          have step : q ∣ j*euclidProduct b :=
            Nat.dvd_mul_left_of_dvd (dvd_euclidProduct (by have := hq.1; omega) hsmall) j
          have prev := old q hq hsmall
          by_cases tq : q=2
          · subst q; simp only [Want,ite_true] at prev ⊢; exact Nat.dvd_add prev step
          · simp only [Want,ite_eq_right tq] at prev ⊢
            intro i hdiv
            apply prev i
            apply (Nat.dvd_add_iff_left step).mpr
            simpa [T,Nat.add_assoc] using hdiv
      · exact ⟨D,hD,fun q hq hqb => old q hq (by
          by_cases h : q=b+1
          · exact False.elim (hp (h ▸ hq))
          · omega)⟩
  obtain ⟨D,hD,good⟩ := crt B
  have htwo : 2∣D := by
    have two : IsPrime 2 := by decide
    simpa [Want] using good 2 two (by dsimp [B]; omega)
  let red q := IsPrime q ∧ ∃ i, i≤m+1 ∧ q ∣ f i
  let blue q := IsPrime q ∧ ∃ i, i≤m+1 ∧ q ∣ f i+D
  refine ⟨D,B+D,hD,htwo,red,blue,?_,?_,?_⟩
  · rintro q ⟨hq,i,hi,hqi⟩
    have le := Nat.le_of_dvd (size i hi).1 hqi
    have hB := (size i hi).2
    refine ⟨by omega,?_⟩
    rintro ⟨_,j,_,hd⟩
    by_cases h : q=2
    · subst q
      have := odd i; have := Nat.mod_eq_zero_of_dvd hqi; omega
    · have hprev := good q hq (by omega)
      simp only [Want,ite_eq_right h] at hprev
      exact hprev j hd
  · rintro q ⟨_,i,hi,hd⟩
    have hs := size i hi
    have := Nat.le_of_dvd (by omega : 0<f i+D) hd
    omega
  · intro col hr hb i hi
    exact ⟨fun q hq hd => hr q ⟨hq,i,hi,hd⟩, fun q hq hd => hb q ⟨hq,i,hi,hd⟩⟩

theorem survivor_admissible (col : Nat → Bool) (D : Nat) (a : Nat → Nat)
    (hs : ∀ i, Survives col D (a i)) : AdmissibleTail a := by
  intro q hp
  have pos : 0<q := by have := hp.1; omega
  cases he : col q with
  | false =>
    refine ⟨0,pos,?_⟩
    intro i eq
    have := (hs i).1 q hp (Nat.dvd_of_mod_eq_zero eq)
    simp_all
  | true =>
    refine ⟨(q-D%q)%q,Nat.mod_lt _ pos,?_⟩
    intro i eq
    have residue : (a i+D)%q=0 := by
      rw [Nat.add_mod,eq,Nat.mod_add_mod,Nat.sub_add_cancel
        (Nat.le_of_lt (Nat.mod_lt D pos)),Nat.mod_self]
    have := (hs i).2 q hp (Nat.dvd_of_mod_eq_zero residue)
    simp_all

/-- Splice a separately constructed infinite tail onto the finite failed
quadratic prefix, preserving any common predicate on the odd-tail entries. -/
theorem splice_failed_prefix (m : Nat) (hm : 2≤m) (P : Nat → Prop)
    (prefixOK : ∀ i, i≤m+1 → P (graftPrefix m i))
    (t : Nat → Nat) (join : graftPrefix m (m+1) < t 0)
    (inc : ∀ i, t i<t (i+1)) (tailOK : ∀ i, P (t i)) :
    ∃ a : Nat → Nat, a 0=2 ∧ a 1=3 ∧ (∀ n, a n<a (n+1)) ∧
      (∀ i, P (a (i+1))) ∧ (∀ k, 1≤k → k≤m+1 → d a k 0=1) ∧
      d a (m+2) 0=2*m+3 ∧ (∀ i, a (m+3+i)=t i) := by
  let f := graftPrefix m
  let a : Nat → Nat
    | 0 => 2
    | n+1 => if n≤m+1 then f n else t (n-(m+2))
  have pre (j : Nat) (hj : j≤m+2) : a j = liftGap (quadGap m) j := by
    cases j with
    | zero => rfl
    | succ j => simp [a,f,graftPrefix,show j≤m+1 by omega]
  have after (i : Nat) : a (m+3+i)=t i := by
    rw [show m+3+i=(m+2+i)+1 by omega]
    simp [a,show ¬m+2+i≤m+1 by omega]
  have mono (i : Nat) : f i < f (i+1) := by
    change f i < f i + 2*quadGap m i
    dsimp [quadGap]
    split <;> (try split) <;> omega
  have sat (i : Nat) : P (a (i+1)) := by
    by_cases h : i≤m+1
    · simpa [a,h,f] using prefixOK i h
    · simpa [a,h] using tailOK (i-(m+2))
  obtain ⟨good,fail⟩ := quadGap_first_failure m hm
  have eq (k : Nat) (hk : k≤m+2) : d a k 0=d (liftGap (quadGap m)) k 0 :=
    triangle_congr k 0 (fun j _ hj => pre j (by omega))
  refine ⟨a,rfl,by rw [pre 1 (by omega)]; rfl,?_,sat,
    fun k hl hu => (eq k (by omega)).trans (good k hl hu),
    (eq _ (by omega)).trans fail,after⟩
  · intro n
    cases n with
    | zero => rw [pre 0 (by omega),pre 1 (by omega)]; exact (by decide : 2 < 3)
    | succ n =>
      by_cases small : n<m+1
      · simpa [a,show n≤m+1 by omega,show n+1≤m+1 by omega] using mono n
      · by_cases edge : n=m+1
        · subst n
          simpa [a,show ¬m+1+1≤m+1 by omega,f] using join
        · have he : n+1-(m+2)=(n-(m+2))+1 := by omega
          simpa [a,show ¬n≤m+1 by omega,show ¬n+1≤m+1 by omega,he] using inc (n-(m+2))

/-- Graft an arbitrary increasing tail of survivors onto the finite failed
quadratic prefix. Upper bounds on the tail terms and their gaps transfer
at the exact index offset. The supplied bounds can be arbitrary functions. -/
theorem transfer_survivor_tail (m : Nat) (hm : 2≤m) (col : Nat → Bool) (D : Nat)
    (prefixOK : ∀ i, i≤m+1 → Survives col D (graftPrefix m i))
    (t U V : Nat → Nat) (join : graftPrefix m (m+1) < t 0)
    (inc : ∀ i, t i<t (i+1)) (tailOK : ∀ i, Survives col D (t i))
    (bounds : ∀ i, t i≤U i ∧ t (i+1)-t i ≤ V i) :
    ∃ a, a 0=2 ∧ a 1=3 ∧ (∀ n, a n < a (n+1)) ∧
      AdmissibleTail (fun i => a (i+1)) ∧
      (∀ k, 1≤k → k≤m+1 → d a k 0=1) ∧ d a (m+2) 0=2*m+3 ∧
      (∀ i, a (m+3+i)=t i ∧ a (m+3+i)≤U i ∧ a (m+3+i+1)-a (m+3+i)≤V i) := by
  obtain ⟨a,h0,h1,mono,sat,safe,fail,after⟩ :=
    splice_failed_prefix m hm (Survives col D) prefixOK t join inc tailOK
  refine ⟨a,h0,h1,mono,survivor_admissible col D _ sat,safe,fail,?_⟩
  intro i
  rw [after i,show m+3+i+1 = m+3+(i+1) by omega,after (i+1)]
  exact ⟨rfl,bounds i⟩

end Conjecture.ColorGraft
