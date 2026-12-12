import Conjecture.RootContent

namespace Conjecture.RootWindows

open RootContent

/-- Cumulative allowance for half-root excursions above three. This
accounts for both a positive increment and the loss of a guaranteed
two-unit descent at a step where the full root changes. -/
def riseBudget : Nat → Nat
  | 0 => 0
  | t+1 => riseBudget t + 4*(h t 0-3)

private theorem root_odd (t : Nat) : fullRoot t%2=1 := prime_left_odd (by omega)

theorem root_step_budget (t : Nat) (avoid : fullRoot t≠1) :
    fullRoot (t+1)+riseBudget t ≤ fullRoot t+riseBudget (t+1) := by
  have odd := root_odd t
  have next := prime_left_step t
  change fullRoot (t+1)=absDiff (fullRoot t) (2*h t 0) at next
  unfold absDiff at next
  rw [riseBudget]
  omega

theorem root_change_budget (t : Nat) (avoid : fullRoot t≠1)
    (changeRoot : fullRoot (t+1)≠fullRoot t) :
    fullRoot (t+1)+riseBudget t+2 ≤ fullRoot t+riseBudget (t+1) := by
  have odd := root_odd t
  have oddNext := root_odd (t+1)
  have next := prime_left_step t
  change fullRoot (t+1)=absDiff (fullRoot t) (2*h t 0) at next
  unfold absDiff at next
  rw [riseBudget]
  omega

/-- On an interval containing no unit, the end root can rise by at most
its increase of the cumulative budget. -/
theorem root_interval_budget (T E : Nat) (fit : T≤E)
    (avoid : ∀ t, T≤t → t<E → fullRoot t≠1) :
    fullRoot E+riseBudget T≤fullRoot T+riseBudget E := by
  have go (n : Nat) (inside : T+n≤E) :
      fullRoot (T+n)+riseBudget T≤fullRoot T+riseBudget (T+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have prev := ih (by omega)
      have step := root_step_budget (T+n) (avoid _ (by omega) (by omega))
      rw [show T+(n+1)=T+n+1 by omega]
      omega
  simpa only [Nat.add_sub_cancel' fit] using go (E-T) (by omega)

private theorem changed_of_gcd_one (T E : Nat) (fit : T≤E)
    (avoid : fullRoot T≠1) (one : rootIntervalGcd T E=1) :
    ∃ t, T≤t ∧ t<E ∧ fullRoot (t+1)≠fullRoot t := by
  apply Classical.byContradiction
  intro absent
  have eq (n : Nat) (inside : T+n≤E) : fullRoot (T+n)=fullRoot T := by
    induction n with
    | zero => simp
    | succ n ih =>
      have step : fullRoot (T+n+1)=fullRoot (T+n) := by
        apply Classical.byContradiction
        intro ch
        exact absent ⟨T+n,by omega,by omega,ch⟩
      rw [show T+(n+1)=T+n+1 by omega,step,ih (by omega)]
  have div : fullRoot T ∣ rootIntervalGcd T E := by
    apply (dvd_rootIntervalGcd_iff _ _ _ fit).mpr
    intro t lo hi
    have e := eq (t-T) (by omega)
    rw [Nat.add_sub_cancel' lo] at e
    rw [e]
    exact Nat.dvd_refl _
  rw [one] at div
  exact avoid (Nat.eq_one_of_dvd_one div)

/-- A gcd-one subinterval within a unit-free stretch consumes at least two
units of the root-plus-budget inequality, even if the root is not monotone. -/
theorem gcd_one_interval_budget (T E : Nat) (fit : T≤E)
    (avoid : ∀ t, T≤t → t≤E → fullRoot t≠1)
    (one : rootIntervalGcd T E=1) :
    fullRoot E+riseBudget T+2≤fullRoot T+riseBudget E := by
  obtain ⟨t,lo,hi,ch⟩ := changed_of_gcd_one T E fit (avoid T (by omega) fit) one
  have first := root_interval_budget T t lo (fun j jl ju => avoid j jl (by omega))
  have last := root_interval_budget (t+1) E (by omega) (fun j jl ju => avoid j (by omega) (by omega))
  have step := root_change_budget t (avoid t lo (by omega)) ch
  omega

/-- Adjacent inclusive gcd-one windows may share their endpoints. Their
strict-change steps lie in disjoint half-open windows, so the budgets
telescope without double counting. -/
theorem gcd_one_chain_budget (cuts : Nat → Nat) (k : Nat)
    (ordered : ∀ j<k, cuts j≤cuts (j+1))
    (avoid : ∀ t, cuts 0≤t → t≤cuts k → fullRoot t≠1)
    (one : ∀ j<k, rootIntervalGcd (cuts j) (cuts (j+1))=1) :
    fullRoot (cuts k)+riseBudget (cuts 0)+2*k≤fullRoot (cuts 0)+riseBudget (cuts k) := by
  have go (j : Nat) (inside : j≤k) : cuts j≤cuts k := by
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le inside
    have steps (s : Nat) (hs : j+s≤k) : cuts j≤cuts (j+s) := by
      induction s with
      | zero => simp
      | succ s ih =>
        exact Nat.le_trans (ih (by omega)) (ordered (j+s) (by omega))
    rw [hr]
    exact steps r (by omega)
  have start (j : Nat) (inside : j≤k) : cuts 0≤cuts j := by
    induction j with
    | zero => exact Nat.le_refl _
    | succ j ih => exact Nat.le_trans (ih (by omega)) (ordered j (by omega))
  have chain (j : Nat) (inside : j≤k) :
      fullRoot (cuts j)+riseBudget (cuts 0)+2*j≤fullRoot (cuts 0)+riseBudget (cuts j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have old := ih (by omega)
      have cur := gcd_one_interval_budget (cuts j) (cuts (j+1)) (ordered j (by omega))
        (fun t lo hi => avoid t (Nat.le_trans (start j (by omega)) lo) (Nat.le_trans hi (go (j+1) inside))) (one j (by omega))
      omega
  exact chain k (by omega)

private theorem budget_constant (T E : Nat) (fit : T≤E)
    (cap : ∀ t, T≤t → t<E → h t 0≤3) : riseBudget E=riseBudget T := by
  have go (n : Nat) (inside : T+n≤E) : riseBudget (T+n)=riseBudget T := by
    induction n with
    | zero => simp
    | succ n ih =>
      have small := cap (T+n) (by omega) (by omega)
      rw [show T+(n+1)=T+n+1 by omega,riseBudget,ih (by omega)]
      omega
  simpa only [Nat.add_sub_cancel' fit] using go (E-T) (by omega)

/-- The full roots are nonincreasing on any unit-free interval with all
half roots at most three (including the first step, excluding the end). -/
theorem capped_root_nonincrease (T E : Nat) (fit : T≤E)
    (avoid : ∀ t, T≤t → t<E → fullRoot t≠1)
    (cap : ∀ t, T≤t → t<E → h t 0≤3) : fullRoot E≤fullRoot T := by
  have bound := root_interval_budget T E fit avoid
  rw [budget_constant T E fit cap] at bound
  omega

/-- A cap-three unit-free interval of gcd one forces a drop of at least two. -/
theorem capped_gcd_one_drop (T E : Nat) (fit : T≤E)
    (avoid : ∀ t, T≤t → t≤E → fullRoot t≠1)
    (cap : ∀ t, T≤t → t<E → h t 0≤3)
    (one : rootIntervalGcd T E=1) : fullRoot E+2≤fullRoot T := by
  have bound := gcd_one_interval_budget T E fit avoid one
  rw [budget_constant T E fit cap] at bound
  omega

/-- Every gcd-one window in a cap-three unit-free chain uses at least two
units of the starting full root. -/
theorem capped_gcd_one_chain (cuts : Nat → Nat) (k : Nat)
    (ordered : ∀ j<k, cuts j≤cuts (j+1))
    (avoid : ∀ t, cuts 0≤t → t≤cuts k → fullRoot t≠1)
    (cap : ∀ t, cuts 0≤t → t<cuts k → h t 0≤3)
    (one : ∀ j<k, rootIntervalGcd (cuts j) (cuts (j+1))=1) :
    fullRoot (cuts k)+2*k≤fullRoot (cuts 0) := by
  have fit (j : Nat) (inside : j≤k) : cuts 0≤cuts j := by
    induction j with
    | zero => exact Nat.le_refl _
    | succ j ih => exact Nat.le_trans (ih (by omega)) (ordered j (by omega))
  have bound := gcd_one_chain_budget cuts k ordered avoid one
  rw [budget_constant (cuts 0) (cuts k) (fit k (by omega)) cap] at bound
  omega


/-- A sufficiently long chain of content-one windows must encounter
a unit or a half-root excursion above three. The latter alternative
is confined to a step within the chain, not after its endpoint. -/
theorem chain_unit_or_excursion (cuts : Nat → Nat) (k : Nat)
    (ordered : ∀ j<k, cuts j≤cuts (j+1))
    (one : ∀ j<k, rootIntervalGcd (cuts j) (cuts (j+1))=1)
    (long : fullRoot (cuts 0)<3+2*k) :
    (∃ t, cuts 0≤t ∧ t≤cuts k ∧ fullRoot t=1) ∨
      (∃ t, cuts 0≤t ∧ t<cuts k ∧ 4≤h t 0) := by
  apply Classical.byContradiction
  intro neither
  have avoid (t : Nat) (lo : cuts 0≤t) (hi : t≤cuts k) : fullRoot t≠1 :=
    fun e => neither (Or.inl ⟨t,lo,hi,e⟩)
  have cap (t : Nat) (lo : cuts 0≤t) (hi : t<cuts k) : h t 0≤3 := by
    apply Nat.le_of_not_gt
    intro big
    exact neither (Or.inr ⟨t,lo,hi,big⟩)
  have fit (j : Nat) (inside : j≤k) : cuts 0≤cuts j := by
    induction j with
    | zero => exact Nat.le_refl _
    | succ j ih => exact Nat.le_trans (ih (by omega)) (ordered j (by omega))
  have last := avoid (cuts k) (fit k (by omega)) (by omega)
  have odd := root_odd (cuts k)
  have cost := capped_gcd_one_chain cuts k ordered avoid cap one
  omega

end Conjecture.RootWindows
