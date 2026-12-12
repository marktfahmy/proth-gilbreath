import Conjecture.DyadicFirewall

namespace Conjecture.FoldInterval

/-- From any interval of `2^T * L` consecutive natural inputs, a list of
`T` absolute-value folds preserves a consecutive subinterval of length
`L` with slope either +1 or −1. The output interval has lower endpoint
`y` in either orientation. The upper input bound is exclusive. -/
theorem endpointFold_affine_chart (cs : List Nat) (low L : Nat) (pos : 0<L) :
    ∃ x y, low≤x ∧ x+L≤low+2^cs.length*L ∧
      ((∀ j<L, endpointFold cs (x+j)=y+j) ∨
       (∀ j<L, endpointFold cs (x+j)=y+(L-1-j))) := by
  induction cs generalizing low with
  | nil =>
    refine ⟨low,low,Nat.le_refl _,by simp,Or.inl ?_⟩
    intro j _
    rfl
  | cons c cs ih =>
    let B := 2^cs.length*L
    have posB : 0<B := Nat.mul_pos (Nat.pow_pos (by decide)) pos
    have size : 2^(c::cs).length*L=2*B := by
      simp [List.length_cons,Nat.pow_succ,B,Nat.mul_left_comm,Nat.mul_comm]
    rw [size]
    by_cases mid : c≤low+B
    · -- Keep the upper half of the input interval, on the increasing side.
      let start := low+B-c
      obtain ⟨z,y,hz,hhi,chart⟩ := ih start
      change z+L≤start+B at hhi
      let x := c+z
      have hx : low≤x ∧ x+L≤low+2*B := by
        dsimp [start,x] at *
        omega
      have first (j : Nat) : absDiff c (x+j)=z+j := by
        unfold absDiff
        dsimp [x]
        omega
      refine ⟨x,y,hx.1,hx.2,?_⟩
      rcases chart with chart|chart
      · left
        intro j hj
        change endpointFold cs (absDiff c (x+j))=y+j
        rw [first]
        exact chart j hj
      · right
        intro j hj
        change endpointFold cs (absDiff c (x+j))=y+(L-1-j)
        rw [first]
        exact chart j hj
    · -- Keep the lower half, whose image runs in reverse order.
      let start := c-(low+B-1)
      obtain ⟨z,y,hz,hhi,chart⟩ := ih start
      change z+L≤start+B at hhi
      let x := c-(z+L-1)
      have hx : low≤x ∧ x+L≤low+2*B := by
        dsimp [start,x] at *
        omega
      have first (j : Nat) (hj : j<L) :
          absDiff c (x+j)=z+(L-1-j) := by
        unfold absDiff
        dsimp [start,x] at *
        omega
      refine ⟨x,y,hx.1,hx.2,?_⟩
      rcases chart with chart|chart
      · right
        intro j hj
        change endpointFold cs (absDiff c (x+j))=y+(L-1-j)
        rw [first j hj]
        exact chart (L-1-j) (by omega)
      · left
        intro j hj
        change endpointFold cs (absDiff c (x+j))=y+j
        rw [first j hj,chart (L-1-j) (by omega)]
        omega

/-- Running excess of the upper bound above one. A new reflection at c
can leave excess c−1, while subtraction reduces the old excess by c. -/
def scan : List Nat → Nat → Nat
  | [], q => q
  | c::cs, q => scan cs (max (c-1) (q-c))

private theorem step_bounds (c S q : Nat) :
    let U := max (1+c+S) (1+q)
    max (0-c) (c-U) = 0 ∧
      max (absDiff c 0) (absDiff c U) =
        max (1+S) (1+max (c-1) (q-c)) := by
  intro U
  dsimp [U]
  unfold absDiff
  omega

/-- Starting from the interval that includes one plus the entire sibling
sum, each partial fold has zero lower bound. The exact upper bound is
the greater of one plus the untouched sum and one plus the scanned
excess. This includes arbitrary starting excess q. -/
theorem endpointBounds_scan_prefix (pre tail : List Nat) (q : Nat) :
    endpointBounds pre 0 (max (1+(pre++tail).sum) (1+q)) =
      (0,max (1+tail.sum) (1+scan pre q)) := by
  induction pre generalizing q with
  | nil => rfl
  | cons c cs ih =>
    have e : 1+((c::cs)++tail).sum=1+c+(cs++tail).sum := by
      simp only [List.cons_append,List.sum_cons]
      omega
    rw [e]
    change endpointBounds cs
      (max (0-c) (c-max (1+c+(cs++tail).sum) (1+q)))
      (max (absDiff c 0) (absDiff c (max (1+c+(cs++tail).sum) (1+q)))) =
      (0,max (1+tail.sum) (1+scan cs (max (c-1) (q-c))))
    have step := step_bounds c (cs++tail).sum q
    rw [step.1,step.2,ih]

/-- The whole fold maps the initial inclusive interval onto the interval
from zero to one plus the final excess. -/
theorem endpointBounds_scan (cs : List Nat) (q : Nat) :
    endpointBounds cs 0 (max (1+cs.sum) (1+q)) =
      (0,1+scan cs q) := by
  have h := endpointBounds_scan_prefix cs [] q
  simp only [List.append_nil,List.sum_nil,Nat.add_zero] at h
  rw [show max 1 (1+scan cs q)=1+scan cs q by omega] at h
  exact h

theorem endpointFold_scan_range_general (cs : List Nat) (q y : Nat) :
    y≤1+scan cs q ↔ ∃ x, x≤max (1+cs.sum) (1+q) ∧ endpointFold cs x=y := by
  have image := endpointBounds_image cs 0 (max (1+cs.sum) (1+q)) y (Nat.zero_le _)
  rw [endpointBounds_scan] at image
  simpa using image

/-- Exact range on every candidate through one plus the complete sibling sum.
Every value in the stated interval is attained, not merely bounded above. -/
theorem endpointFold_scan_range (cs : List Nat) (y : Nat) :
    y≤1+scan cs 0 ↔ ∃ x, x≤1+cs.sum ∧ endpointFold cs x=y := by
  have h := endpointFold_scan_range_general cs 0 y
  rw [show max (1+cs.sum) (1+0)=1+cs.sum by omega] at h
  exact h

theorem endpointFold_shield_iff (cs : List Nat) :
    (∀ x, x≤1+cs.sum → endpointFold cs x≤1) ↔ scan cs 0=0 := by
  constructor
  · intro shield
    obtain ⟨x,hx,top⟩ := (endpointFold_scan_range cs (1+scan cs 0)).mp
      (Nat.le_refl _)
    have h := shield x hx
    omega
  · intro zero x hx
    have h := (endpointFold_scan_range cs (endpointFold cs x)).mpr ⟨x,hx,rfl⟩
    omega

/-- At and above the sibling sum every fold only subtracts its sibling. -/
theorem endpointFold_top (cs : List Nat) (x : Nat) (large : cs.sum≤x) :
    endpointFold cs x=x-cs.sum := by
  induction cs generalizing x with
  | nil => simp [endpointFold]
  | cons c cs ih =>
    simp only [List.sum_cons] at large ⊢
    have first : absDiff c x=x-c := by unfold absDiff; omega
    rw [endpointFold,first,ih (x-c) (by omega)]
    omega

/-- No endpoint beyond the complete-sum threshold is successful. -/
theorem endpointFold_overshoot (cs : List Nat) (x : Nat) (large : 1+cs.sum<x) :
    2≤endpointFold cs x := by
  rw [endpointFold_top cs x (by omega)]
  omega

end Conjecture.FoldInterval
