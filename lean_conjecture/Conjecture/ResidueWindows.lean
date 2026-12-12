import Conjecture.WindowCompact
import Conjecture.ResidueGraft

namespace Conjecture.ResidueWindows

open ResidueGraft

/-- Each prime below k has one forbidden residue; other coordinates are ignored. -/
def Passes (k : Nat) (r : (q : Fin k) → Fin (q.val+1)) (x : Nat) : Prop :=
  ∀ q, IsPrime q.val → x%q.val ≠ (r q).val

/-- A finite test, even when the two horizon functions are unbounded. -/
def FiniteQuotas (m B k : Nat) (U G : Nat → Nat) : Prop :=
  ∃ r : (q : Fin k) → Fin (q.val+1),
    (∀ q, IsPrime q.val → (r q).val<q.val) ∧
    (∀ i : Fin (m+2), Passes k r (ColorGraft.graftPrefix m i)) ∧
    (∀ n : Fin k, n.val+1 ≤ windowCount (Passes k r) B (U n)) ∧
    (∀ j : Fin k, 1 ≤ windowCount (Passes k r) (B+j.val) (G (B+j.val)))

def GlobalQuotas (m B : Nat) (U G : Nat → Nat) : Prop :=
  ∃ r : Nat → Nat, (∀ q, IsPrime q → r q<q) ∧
    (∀ i, i≤m+1 → Avoids r (ColorGraft.graftPrefix m i)) ∧
    (∀ n, n+1 ≤ windowCount (Avoids r) B (U n)) ∧
    (∀ x, B≤x → 1 ≤ windowCount (Avoids r) x (G x))

/-- Exact local-to-global principle. Only lower survivor counts are prescribed.
One forbidden-prime witness for each rejected point in a fixed finite window
is sufficient to pass its lower bound to the limit. -/
theorem finite_residue_quotas_iff (m B : Nat) (U G : Nat → Nat) :
    (∀ k, FiniteQuotas m B k U G) ↔ GlobalQuotas m B U G := by
  classical
  let partialOK (k : Nat) (r : Nat → Nat) (x : Nat) :=
    ∀ q, q<k → IsPrime q → x%q ≠ r q
  have countMono (P Q : Nat → Prop) (a l : Nat)
      (sub : ∀ j, j<l → P (a+1+j) → Q (a+1+j)) :
      windowCount P a l ≤ windowCount Q a l := by
    unfold windowCount
    apply List.Nodup.length_le_of_subset (List.nodup_range.filter _)
    intro j hj
    obtain ⟨mem,hp⟩ := List.mem_filter.mp hj
    exact List.mem_filter.mpr ⟨mem,by simpa using sub j (List.mem_range.mp mem) (by simpa using hp)⟩
  let OK (k : Nat) (r : Nat → Nat) :=
    (∀ q, r q≤q) ∧ (∀ q, q<k → IsPrime q → r q<q) ∧
    (∀ i, i≤m+1 → partialOK k r (ColorGraft.graftPrefix m i)) ∧
    (∀ n, n<k → n+1 ≤ windowCount (partialOK k r) B (U n)) ∧
    (∀ j, j<k → 1 ≤ windowCount (partialOK k r) (B+j) (G (B+j)))
  constructor
  · intro finite
    have stage (k : Nat) : ∃ r, OK k r := by
      obtain ⟨v,hv,pre,large,small⟩ := finite k
      let r (q : Nat) := if h : q<k then (v ⟨q,h⟩).val else 0
      have eq : partialOK k r = Passes k v := by
        funext x
        apply propext
        constructor
        · intro h q hp
          simpa [r,q.isLt] using h q q.isLt hp
        · intro h q hq hp
          simpa [r,hq] using h ⟨q,hq⟩ hp
      refine ⟨r,?_,?_,?_,?_,?_⟩
      · intro q
        dsimp [r]; split
        · next h => exact Nat.le_of_lt_succ (v ⟨q,h⟩).isLt
        · omega
      · intro q hq hp
        simpa [r,hq] using hv ⟨q,hq⟩ hp
      · intro i hi
        rw [eq]; exact pre ⟨i,by omega⟩
      · intro n hn
        rw [eq]; exact large ⟨n,hn⟩
      · intro j hj
        rw [eq]; exact small ⟨j,hj⟩
    have restrict (k l : Nat) (r : Nat → Nat) (hkl : k≤l) (w : OK l r) : OK k r := by
      have sub (x : Nat) (h : partialOK l r x) : partialOK k r x :=
        fun q hq hp => h q (by omega) hp
      exact ⟨w.1,fun q hq => w.2.1 q (by omega),fun i hi => sub _ (w.2.2.1 i hi),
        fun n hn => Nat.le_trans (w.2.2.2.1 n (by omega)) (countMono _ _ _ _ (fun _ _ => sub _)),
        fun j hj => Nat.le_trans (w.2.2.2.2 j (by omega)) (countMono _ _ _ _ (fun _ _ => sub _))⟩
    obtain ⟨r,diag⟩ := WindowCompact.diagonal_windows OK id restrict (fun _ _ w => w.1) stage
    have window (a l k : Nat) : ∃ K g, k≤K ∧ OK K g ∧
        windowCount (partialOK K g) a l ≤ windowCount (Avoids r) a l := by
      have cutoff (v : Nat) : ∃ T, ∀ j, j<v →
          ¬Avoids r (a+1+j) → ∃ q, q<T ∧ IsPrime q ∧ (a+1+j)%q=r q := by
        induction v with
        | zero => exact ⟨0,by intro j h; omega⟩
        | succ v ih =>
          obtain ⟨T,hT⟩ := ih
          by_cases ok : Avoids r (a+1+v)
          · exact ⟨T,fun j hj bad => hT j (by by_cases e : j=v; exact False.elim (bad (e ▸ ok)); omega) bad⟩
          · have hit : ∃ q, IsPrime q ∧ (a+1+v)%q=r q := by
              apply Classical.byContradiction
              exact fun nh => ok (fun q hp eq => nh ⟨q,hp,eq⟩)
            obtain ⟨p,hp,he⟩ := hit
            refine ⟨max T (p+1),?_⟩
            intro j hj bad
            by_cases e : j=v
            · exact ⟨p,by omega,hp,e ▸ he⟩
            · obtain ⟨q,hq,hp,eq⟩ := hT j (by omega) bad
              exact ⟨q,by omega,hp,eq⟩
      obtain ⟨T,hT⟩ := cutoff l
      let K := max k T
      obtain ⟨g,w,eq⟩ := diag K K
      refine ⟨K,g,by dsimp [K]; omega,w,countMono _ _ _ _ ?_⟩
      intro j hj localOK
      apply Classical.byContradiction
      intro bad
      obtain ⟨q,hq,hp,hit⟩ := hT j hj bad
      have hqK : q<K := by dsimp [K]; omega
      exact localOK q hqK hp (hit.trans (eq q hqK).symm)
    refine ⟨r,?_,?_,?_,?_⟩
    · intro q hp
      obtain ⟨g,w,e⟩ := diag (q+1) (q+1)
      rw [←e q (by omega)]
      exact w.2.1 q (by omega) hp
    · intro i hi q hp
      obtain ⟨g,w,e⟩ := diag (q+1) (q+1)
      rw [←e q (by omega)]
      exact w.2.2.1 i hi q (by omega) hp
    · intro n
      obtain ⟨K,g,hl,w,le⟩ := window B (U n) (n+1)
      exact Nat.le_trans (w.2.2.2.1 n (by omega)) le
    · intro x hx
      let j := x-B
      have e : B+j=x := by dsimp [j]; omega
      obtain ⟨K,g,hl,w,le⟩ := window x (G x) (j+1)
      exact Nat.le_trans (by simpa only [e] using w.2.2.2.2 j (by omega)) le
  · rintro ⟨r,valid,pre,large,small⟩ k
    let v (q : Fin k) : Fin (q.val+1) := ⟨min (r q) q.val,by omega⟩
    have same (q : Fin k) (hp : IsPrime q.val) : (v q).val = r q :=
      Nat.min_eq_left (Nat.le_of_lt (valid q hp))
    have sub (x : Nat) (w : Avoids r x) : Passes k v x :=
      fun q hp => (same q hp).symm ▸ w q hp
    exact ⟨v,fun q hp => (same q hp).symm ▸ valid q hp,
      fun i => sub _ (pre i (by have := i.isLt; omega)),
      fun n => Nat.le_trans (large n) (countMono _ _ _ _ (fun _ _ => sub _)),
      fun j => Nat.le_trans (small (B+j.val) (by omega)) (countMono _ _ _ _ (fun _ _ => sub _))⟩

/-- Finite modular certificates at every scale imply a single countermodel with
both size and maximal-gap bounds and the specified first failing row. -/
theorem graft_from_finite_residue_quotas (m B : Nat) (hm : 2≤m)
    (cutoff : ColorGraft.graftPrefix m (m+1) ≤ B) (U G : Nat → Nat)
    (finite : ∀ k, FiniteQuotas m B k U G) :
    ∃ a : Nat → Nat, a 0=2 ∧ a 1=3 ∧ (∀ n, a n<a (n+1)) ∧
      Admissibility.AdmissibleTail (fun i => a (i+1)) ∧
      (∀ k, 1≤k → k≤m+1 → d a k 0=1) ∧ d a (m+2) 0=2*m+3 ∧
      (∀ i, a (m+3+i) ≤ B+U i ∧
        a (m+3+i+1)-a (m+3+i) ≤ G (a (m+3+i))) := by
  obtain ⟨r,valid,pre,large,small⟩ := (finite_residue_quotas_iff m B U G).mp finite
  exact graft_from_residue_windows m B hm r U G valid pre cutoff large small

end Conjecture.ResidueWindows
