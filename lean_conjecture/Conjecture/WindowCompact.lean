import Conjecture.Defs

namespace Conjecture.WindowCompact

/-- Simultaneously realize every finite piece of a window experiment with
finitely many choices at each coordinate. The returned sequence agrees with
an arbitrarily good witness on each prescribed initial segment. -/
theorem diagonal_windows (OK : Nat → (Nat → Nat) → Prop)
    (bound : Nat → Nat)
    (smaller : ∀ k l c, k≤l → OK l c → OK k c)
    (bounded : ∀ k c, OK k c → ∀ n, c n≤bound n)
    (finite : ∀ k, ∃ c, OK k c) :
    ∃ c : Nat → Nat, ∀ n k, ∃ g, OK k g ∧ ∀ q, q<n → g q=c q := by
  classical
  let Live (n : Nat) (c : Nat → Nat) := ∀ k, ∃ g, OK k g ∧ ∀ q, q<n → g q=c q
  have root : Live 0 (fun _ => 0) := by
    intro k
    obtain ⟨g,hg⟩ := finite k
    exact ⟨g,hg,by intro q h; omega⟩
  have branch (n : Nat) (c : Nat → Nat) (hc : Live n c) :
      ∃ b : Nat, Live (n+1) (fun q => if q=n then b else c q) := by
    apply Classical.byContradiction
    intro hn
    have cutoff (b : Nat) : ∃ k, ∀ g, OK k g →
        ¬(∀ q, q<n+1 → g q=(if q=n then b else c q)) := by
      apply Classical.byContradiction
      intro h
      apply hn
      refine ⟨b,?_⟩
      intro k
      apply Classical.byContradiction
      intro hk
      exact h ⟨k,fun g hg he => hk ⟨g,hg,he⟩⟩
    let cut (b : Nat) := Classical.choose (cutoff b)
    have simultaneous (v : Nat) : ∃ k, ∀ b, b<v → cut b≤k := by
      induction v with
      | zero => exact ⟨0, by intro b h; omega⟩
      | succ v ih =>
        obtain ⟨k,hk⟩ := ih
        refine ⟨max k (cut v),?_⟩
        intro b hb
        by_cases he : b=v
        · subst b; omega
        · have := hk b (by omega); omega
    obtain ⟨k,hk⟩ := simultaneous (bound n+1)
    obtain ⟨g,hg,agree⟩ := hc k
    apply Classical.choose_spec (cutoff (g n)) g (smaller _ k g (hk _ (by have := bounded k g hg n; omega)) hg)
    intro q hq
    split
    · congr 1
    · exact agree q (by omega)
  let next (n : Nat) (v : {c // Live n c}) : {c // Live (n+1) c} :=
    ⟨fun q => if q=n then Classical.choose (branch n v.val v.property) else v.val q,
     Classical.choose_spec (branch n v.val v.property)⟩
  let chain (n : Nat) : {c // Live n c} :=
    Nat.rec (motive := fun n => {c // Live n c}) ⟨_,root⟩ next n
  let answer (q : Nat) := (chain (q+1)).val q
  have stable (n q : Nat) (hq : q<n) : (chain n).val q = answer q := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases eq : q=n
      · subst q; rfl
      · change (if q=n then _ else (chain n).val q) = answer q
        rw [ite_eq_right eq]
        exact ih (by omega)
  refine ⟨answer,?_⟩
  intro n k
  obtain ⟨g,hg,agree⟩ := (chain n).property k
  exact ⟨g,hg,fun q hq => (agree q hq).trans (stable n q hq)⟩

end Conjecture.WindowCompact
