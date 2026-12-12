import Conjecture.Defs

namespace Conjecture

/-- A geometric progression with ratio two is a stationary difference row. -/
theorem dyadic_stable_cone (a : Nat → Nat) (t i : Nat)
    (ha : ∀ j, i ≤ j → j ≤ i+t → a j = 2^j) : d a t i = 2^i := by
  induction t generalizing i with
  | zero => exact ha i (by omega) (by omega)
  | succ t ih =>
    change absDiff (d a t i) (d a t (i+1)) = _
    rw [ih i (fun j h₁ h₂ => ha j h₁ (by omega)),
        ih (i+1) (fun j h₁ h₂ => ha j (by omega) (by omega)), Nat.pow_succ]
    unfold absDiff
    omega

/-- Changing the last site of a doubling word to any value up to its original
value still bounds the apex at the original left endpoint. -/
theorem dyadic_endpoint_bound (a : Nat → Nat) (t i : Nat)
    (ha : ∀ j, i ≤ j → j < i+t → a j = 2^j)
    (hend : a (i+t) ≤ 2^(i+t)) : d a t i ≤ 2^i := by
  induction t generalizing i with
  | zero => simpa [d] using hend
  | succ t ih =>
    change absDiff (d a t i) (d a t (i+1)) ≤ _
    rw [dyadic_stable_cone a t i (fun j h₁ h₂ => ha j h₁ (by omega))]
    have hr : d a t (i+1) ≤ 2^(i+1) := by
      apply ih (i+1) (fun j h₁ h₂ => ha j (by omega) (by omega))
      simpa [Nat.add_assoc, Nat.add_comm 1 t] using hend
    rw [Nat.pow_succ] at hr
    unfold absDiff
    omega

/-- Fold an unknown endpoint successively against the fixed neighboring sites. -/
def endpointFold : List Nat → Nat → Nat
  | [], x => x
  | c::cs, x => endpointFold cs (absDiff c x)

theorem endpointFold_append (cs bs : List Nat) (x : Nat) :
    endpointFold (cs ++ bs) x = endpointFold bs (endpointFold cs x) := by
  induction cs generalizing x with
  | nil => rfl
  | cons c cs ih => exact ih (absDiff c x)

/-- The fixed neighbors for a cone, ordered from bottom input to apex. -/
def endpointNeighbors (a : Nat → Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | t+1, i => endpointNeighbors a t (i+1) ++ [d a t i]

theorem endpointNeighbors_length (a : Nat → Nat) (t i : Nat) :
    (endpointNeighbors a t i).length = t := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih => simp [endpointNeighbors, ih]

theorem fixed_cone_value {a b : Nat → Nat} (t i : Nat)
    (hab : ∀ j, i ≤ j → j ≤ i+t → b j = a j) : d b t i = d a t i := by
  induction t generalizing i with
  | zero => exact hab i (by omega) (by omega)
  | succ t ih =>
    simp only [d]
    rw [ih i (fun j h₁ h₂ => hab j h₁ (by omega)),
        ih (i+1) (fun j h₁ h₂ => hab j (by omega) (by omega))]

theorem difference_eq_endpointFold {a b : Nat → Nat} (t i : Nat)
    (hab : ∀ j, i ≤ j → j < i+t → b j = a j) :
    d b t i = endpointFold (endpointNeighbors a t i) (b (i+t)) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    simp only [d, endpointNeighbors, endpointFold_append, endpointFold]
    rw [fixed_cone_value t i (fun j h₁ h₂ => hab j h₁ (by omega)),
        ih (i+1) (fun j h₁ h₂ => hab j (by omega) (by omega))]
    congr 3 <;> omega

/-- One absolute-value fold maps some monotone subinterval onto an integer
interval of at least half the diameter of the original interval. -/
theorem fold_interval_lower (c low high : Nat) (hlh : low ≤ high) :
    ∃ l u : Nat, l ≤ u ∧ high-low ≤ 2*(u-l) ∧
      ∀ y, l ≤ y → y ≤ u → ∃ x, low ≤ x ∧ x ≤ high ∧ absDiff c x = y := by
  unfold absDiff
  by_cases h₁ : c ≤ low
  · exact ⟨low-c, high-c, by omega, by omega,
      fun y hy₁ hy₂ => ⟨c+y, by omega, by omega, by omega⟩⟩
  by_cases h₂ : high ≤ c
  · exact ⟨c-high, c-low, by omega, by omega,
      fun y hy₁ hy₂ => ⟨c-y, by omega, by omega, by omega⟩⟩
  by_cases h₃ : c-low ≤ high-c
  · exact ⟨0, high-c, by omega, by omega,
      fun y hy₁ hy₂ => ⟨c+y, by omega, by omega, by omega⟩⟩
  · exact ⟨0, c-low, by omega, by omega,
      fun y hy₁ hy₂ => ⟨c-y, by omega, by omega, by omega⟩⟩

theorem endpointFold_width (cs : List Nat) (low high : Nat) (hlh : low ≤ high)
    (hs : ∀ x, low ≤ x → x ≤ high → endpointFold cs x ≤ 1) :
    high-low ≤ 2^cs.length := by
  induction cs generalizing low high with
  | nil =>
    have h := hs high hlh (Nat.le_refl high)
    change high ≤ 1 at h
    simpa using (show high-low ≤ 1 by omega)
  | cons c cs ih =>
    obtain ⟨l,u,hlu,hwide,hm⟩ := fold_interval_lower c low high hlh
    have hnext : u-l ≤ 2^cs.length := by
      apply ih l u hlu
      intro y hyl hyu
      obtain ⟨x,hxl,hxu,hxy⟩ := hm y hyl hyu
      rw [← hxy]
      exact hs x hxl hxu
    simp only [List.length_cons, Nat.pow_succ]
    omega

/-- No length-t prefix over arbitrary naturals can absorb every single
endpoint from 0 through M unless M ≤ 2^t. -/
theorem endpoint_firewall_necessary (a : Nat → Nat) (t M : Nat)
    (hs : ∀ b : Nat → Nat, (∀ j, j<t → b j=a j) → b t ≤ M → d b t 0 ≤ 1) :
    M ≤ 2^t := by
  have hb : ∀ x, 0 ≤ x → x ≤ M → endpointFold (endpointNeighbors a t 0) x ≤ 1 := by
    intro x _ hx
    let b : Nat → Nat := fun j => if j=t then x else a j
    have hpre : ∀ j, j<t → b j = a j := by
      intro j hj
      simp [b, Nat.ne_of_lt hj]
    have hfinal := hs b hpre (by simpa [b] using hx)
    rw [difference_eq_endpointFold (a:=a) t 0 (fun j _ hj => hpre j (by omega))] at hfinal
    simpa [b] using hfinal
  have := endpointFold_width (endpointNeighbors a t 0) 0 M (Nat.zero_le M) hb
  simpa [endpointNeighbors_length] using this

/-- Exact trade-off for a finite prefix shielding every single endpoint
in the contiguous alphabet 0,...,M at the indicated depth. -/
theorem endpoint_firewall_exists_iff (t M : Nat) :
    (∃ a : Nat → Nat, ∀ b : Nat → Nat, (∀ j, j<t → b j=a j) →
      b t ≤ M → d b t 0 ≤ 1) ↔ M ≤ 2^t := by
  constructor
  · rintro ⟨a,ha⟩
    exact endpoint_firewall_necessary a t M ha
  · intro hM
    refine ⟨fun j => 2^j, ?_⟩
    intro b hpre hx
    have := dyadic_endpoint_bound b t 0 (fun j _ hj => hpre j (by omega))
      (by simpa using Nat.le_trans hx hM)
    simpa using this

/-- Exact bounds for folding an inclusive integer interval. -/
def endpointBounds : List Nat → Nat → Nat → Nat × Nat
  | [], l, u => (l,u)
  | c::cs, l, u => endpointBounds cs (max (l-c) (c-u))
      (max (absDiff c l) (absDiff c u))

theorem single_fold_image (c l u y : Nat) (hlu : l ≤ u) :
    (max (l-c) (c-u) ≤ y ∧ y ≤ max (absDiff c l) (absDiff c u)) ↔
      ∃ x, l ≤ x ∧ x ≤ u ∧ absDiff c x = y := by
  unfold absDiff
  constructor
  · rintro ⟨hleft,hright⟩
    by_cases ha : l ≤ c-y ∧ c-y ≤ u ∧ y ≤ c
    · exact ⟨c-y, ha.1, ha.2.1, by omega⟩
    · exact ⟨c+y, by omega, by omega, by omega⟩
  · rintro ⟨x,hxl,hxu,hxy⟩
    constructor <;> omega

theorem endpointBounds_image (cs : List Nat) (l u y : Nat) (hlu : l ≤ u) :
    ((endpointBounds cs l u).1 ≤ y ∧ y ≤ (endpointBounds cs l u).2) ↔
    ∃ x, l ≤ x ∧ x ≤ u ∧ endpointFold cs x = y := by
  induction cs generalizing l u with
  | nil => simp [endpointBounds, endpointFold]
  | cons c cs ih =>
    simp only [endpointBounds, endpointFold]
    have h := (single_fold_image c l u (absDiff c l) hlu).2
      ⟨l,Nat.le_refl l,hlu,rfl⟩
    rw [ih _ _ (Nat.le_trans h.1 h.2)]
    constructor
    · rintro ⟨z,hzl,hzu,hzy⟩
      obtain ⟨x,hxl,hxu,hxz⟩ := (single_fold_image c l u z hlu).1 ⟨hzl,hzu⟩
      exact ⟨x,hxl,hxu,hxz ▸ hzy⟩
    · rintro ⟨x,hxl,hxu,hxy⟩
      have hz := (single_fold_image c l u (absDiff c x) hlu).2 ⟨x,hxl,hxu,rfl⟩
      exact ⟨_,hz.1,hz.2,hxy⟩

theorem endpointBounds_ordered (cs : List Nat) (l u : Nat) (hlu : l ≤ u) :
    (endpointBounds cs l u).1 ≤ (endpointBounds cs l u).2 := by
  have h := (endpointBounds_image cs l u (endpointFold cs l) hlu).2
    ⟨l,Nat.le_refl l,hlu,rfl⟩
  exact Nat.le_trans h.1 h.2

/-- For a fixed prefix use only its right diagonal. Every integer between the
computed bounds is attained by a possible endpoint in the prescribed interval. -/
theorem fixed_prefix_apex_range (a : Nat → Nat) (t l u y : Nat) (hlu : l ≤ u) :
    let bounds := endpointBounds (endpointNeighbors a t 0) l u
    (bounds.1 ≤ y ∧ y ≤ bounds.2) ↔
      ∃ b : Nat → Nat, (∀ j, j<t → b j=a j) ∧ l ≤ b t ∧ b t ≤ u ∧ d b t 0=y := by
  dsimp only
  rw [endpointBounds_image _ _ _ _ hlu]
  constructor
  · rintro ⟨x,hxl,hxu,hxy⟩
    let b : Nat → Nat := fun j => if j=t then x else a j
    have hpre : ∀ j, j<t → b j=a j := fun j hj => by simp [b, Nat.ne_of_lt hj]
    refine ⟨b,hpre,by simpa [b] using hxl,by simpa [b] using hxu,?_⟩
    rw [difference_eq_endpointFold (a:=a) t 0 (fun j _ hj => hpre j (by omega))]
    simpa [b] using hxy
  · rintro ⟨b,hpre,hlo,hhi,he⟩
    refine ⟨b t,hlo,hhi,?_⟩
    rw [difference_eq_endpointFold (a:=a) t 0 (fun j _ hj => hpre j (by omega))] at he
    simpa using he

theorem fixed_prefix_firewall_iff (a : Nat → Nat) (t l u : Nat) (hlu : l ≤ u) :
    (∀ b : Nat → Nat, (∀ j, j<t → b j=a j) → l ≤ b t → b t ≤ u → d b t 0 ≤ 1) ↔
    (endpointBounds (endpointNeighbors a t 0) l u).2 ≤ 1 := by
  constructor
  · intro hsafe
    have hr := endpointBounds_ordered (endpointNeighbors a t 0) l u hlu
    obtain ⟨b,hpre,hlo,hhi,hapex⟩ :=
      (fixed_prefix_apex_range a t l u _ hlu).1 ⟨hr,Nat.le_refl _⟩
    exact hapex ▸ hsafe b hpre hlo hhi
  · intro hsafe b hpre hlo hhi
    have hr := (fixed_prefix_apex_range a t l u (d b t 0) hlu).2 ⟨b,hpre,hlo,hhi,rfl⟩
    exact Nat.le_trans hr.2 hsafe

theorem fixed_prefix_forced_failure_iff (a : Nat → Nat) (t l u : Nat) (hlu : l ≤ u) :
    (∀ b : Nat → Nat, (∀ j, j<t → b j=a j) → l ≤ b t → b t ≤ u → 2 ≤ d b t 0) ↔
    2 ≤ (endpointBounds (endpointNeighbors a t 0) l u).1 := by
  constructor
  · intro hfail
    have hr := endpointBounds_ordered (endpointNeighbors a t 0) l u hlu
    obtain ⟨b,hpre,hlo,hhi,hapex⟩ :=
      (fixed_prefix_apex_range a t l u _ hlu).1 ⟨Nat.le_refl _,hr⟩
    exact hapex ▸ hfail b hpre hlo hhi
  · intro hfail b hpre hlo hhi
    have hr := (fixed_prefix_apex_range a t l u (d b t 0) hlu).2 ⟨b,hpre,hlo,hhi,rfl⟩
    exact Nat.le_trans hfail hr.1

/-- An upper bound M on each odd-prime half-gap suffices when the preceding
half-gaps shield every possible endpoint through M. -/
theorem gilbreath_of_prefix_interval_bounds (M : Nat → Nat)
    (hgap : ∀ t, h1 t ≤ M t)
    (hshield : ∀ t, (endpointBounds (endpointNeighbors h1 t 0) 0 (M t)).2 ≤ 1) :
    GilbreathConjecture := by
  apply gilbreath_iff_boundary.2
  intro t
  exact (fixed_prefix_firewall_iff h1 t 0 (M t) (Nat.zero_le _)).2 (hshield t)
    h1 (fun _ _ => rfl) (Nat.zero_le _) (hgap t)

/-- An interval of half-gap values whose every completion gives an active
apex refutes the conjecture if it contains the next actual half-gap. -/
theorem not_gilbreath_of_prefix_interval (t l u : Nat)
    (hlo : l ≤ h1 t) (hhi : h1 t ≤ u)
    (hforce : 2 ≤ (endpointBounds (endpointNeighbors h1 t 0) l u).1) :
    ¬ GilbreathConjecture := by
  intro hG
  have ha := (fixed_prefix_forced_failure_iff h1 t l u (Nat.le_trans hlo hhi)).2 hforce
    h1 (fun _ _ => rfl) hlo hhi
  have hb := gilbreath_iff_boundary.1 hG t
  change d h1 t 0 ≤ 1 at hb
  omega

end Conjecture
