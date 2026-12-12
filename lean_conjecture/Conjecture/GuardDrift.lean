import Conjecture.ExploreLabGrid
import Conjecture.ExploreNewton

namespace Conjecture.GuardDrift

open ExploreNewton

/-- Total observed middle height on a path, from time zero through time n. -/
def charge (Y : Nat → Nat → Nat) (p : Nat → Nat) : Nat → Nat
  | 0 => Y 0 (p 0)
  | n+1 => charge Y p n + Y (n+1) (p (n+1))

private theorem two (a : Nat → Nat) (t i : Nat) :
    d a (t+2) i ≤ absDiff (d a t i) (d a t (i+2)) := by
  change absDiff (absDiff (d a t i) (d a t (i+1)))
    (absDiff (d a t (i+1)) (d a t (i+2))) ≤ _
  unfold absDiff
  omega

/-- Above the middle height, one of the two endpoints must pay for it. -/
theorem four_drift (a : Nat → Nat) (t i : Nat)
    (high : d a t (i+2) < d a (t+4) i) :
    d a (t+4) i + d a t (i+2) ≤ max (d a t i) (d a t (i+4)) := by
  have left := two a t i
  have right := two a t (i+2)
  have final := two a (t+2) i
  simp only [Nat.add_assoc,show 2 + 2 = (4 : Nat) by rfl] at right final
  unfold absDiff at left right final
  omega

private theorem descent (X Y : Nat → Nat → Nat) (R N : Nat)
    (step : ∀ t j, t+j < N → R < X (t+1) j →
      X (t+1) j + Y t j ≤ max (X t j) (X t (j+1)))
    (n i : Nat) (fit : n+i < N) (hi : R < X (n+1) i) :
    ∃ p : Nat → Nat, p n = i ∧ (∀ t < n, p (t+1) ≤ p t ∧ p t ≤ p (t+1)+1) ∧
      X (n+1) i + charge Y p n ≤ max (X 0 (p 0)) (X 0 (p 0+1)) := by
  induction n generalizing i with
  | zero =>
    exact ⟨fun _ => i, rfl, fun t ht => by omega, step 0 i fit hi⟩
  | succ n ih =>
    have paid := step (n+1) i fit hi
    obtain ⟨j, pos, bound⟩ : ∃ j, (i ≤ j ∧ j ≤ i+1) ∧
        X (n+1+1) i + Y (n+1) i ≤ X (n+1) j := by
      by_cases bigger : X (n+1) i ≤ X (n+1) (i+1)
      · exact ⟨i+1, by omega, by omega⟩
      · exact ⟨i, by omega, by omega⟩
    obtain ⟨p, endp, move, cost⟩ := ih j (by omega) (by omega)
    let q := fun t => if t ≤ n then p t else i
    have old (t : Nat) (le : t ≤ n) : q t = p t := ite_eq_left le
    have last : q (n+1) = i := ite_eq_right (by omega)
    have same (t : Nat) (le : t ≤ n) : charge Y q t = charge Y p t := by
      induction t with
      | zero => simp only [charge,old 0 le]
      | succ t ih => rw [charge,charge,ih (by omega),old (t+1) le]
    refine ⟨q, last, ?_, ?_⟩
    · intro t lt
      by_cases ht : t < n
      · rw [old t (by omega),old (t+1) (by omega)]
        exact move t ht
      · rw [show t = n by omega,last,old n (by omega),endp]
        exact pos
    · rw [charge,same n (by omega),last,old 0 (by omega)]
      omega

private theorem parity_cost (Y : Nat → Nat → Nat) (y p : Nat → Nat)
    (par : ∀ t i, Y t i % 2 = d y t i % 2) (n : Nat) :
    pathWeight y p n ≤ charge Y p n := by
  induction n with
  | zero =>
    change d y 0 (p 0) % 2 ≤ Y 0 (p 0)
    rw [← par]
    omega
  | succ n ih =>
    rw [pathWeight,charge,← par]
    omega

private theorem guards_parity (a : Nat → Nat) (s t i : Nat) :
    d a (4*t) (s+4*i+2) % 2 = d (fun j => a (s+4*j+2)) t i % 2 := by
  let y := fun j => a (s+4*j+2)
  let Y := fun t i => d a (4*t) (s+4*i+2)
  change Y t i % 2 = d y t i % 2
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    have jump : Y (t+1) i % 2 = (Y t i % 2 + Y t (i+1) % 2) % 2 := by
      unfold Y
      rw [Nat.mul_succ,show s+4*(i+1)+2=s+4*i+2+4 by omega]
      exact frobenius_jump a 2 _ _
    rw [jump,ih,ih,d,absDiff_bit]

/-- In a finite cone with free amplitudes at stride four, a surviving
tip above 2B pays every intervening guard on a single path. Its parity
cost is the Newton path weight of just the initial guard word. -/
theorem guard_path (a : Nat → Nat) (s n B : Nat)
    (guard : ∀ j ≤ n, a (s+4*j+2) ≤ 2*B)
    (side : ∀ k ≤ 4*(n+1), ¬ 2 ∣ k → a (s+k) ≤ B)
    (high : 2*B < d a (4*(n+1)) s) :
    let Y := fun t i => d a (4*t) (s+4*i+2)
    ∃ p, Moves p n ∧
      pathWeight (fun i => a (s+4*i+2)) p n ≤ charge Y p n ∧
      d a (4*(n+1)) s + charge Y p n ≤ max (a (s+4*p 0)) (a (s+4*(p 0+1))) := by
  let X := fun t i => d a (4*t) (s+4*i)
  let Y := fun t i => d a (4*t) (s+4*i+2)
  have bound (t j : Nat) (fit : t+j < n+1) : Y t j ≤ 2*B := by
    apply ExploreLab.four_grid a B (4*t) (s+4*j+2) (by omega)
    · intro k len div
      obtain ⟨l, rfl⟩ := div
      rw [show s+4*j+2+4*l=s+4*(j+l)+2 by omega]
      exact guard _ (by omega)
    · intro k len odd
      rw [show s+4*j+2+k=s+(4*j+2+k) by omega]
      exact side _ (by omega) (by omega)
  have step (t j : Nat) (fit : t+j < n+1) (hi : 2*B < X (t+1) j) :
      X (t+1) j + Y t j ≤ max (X t j) (X t (j+1)) := by
    have mid : Y t j < X (t+1) j := Nat.lt_of_le_of_lt (bound t j fit) hi
    unfold X Y at mid ⊢
    rw [Nat.mul_succ] at mid
    rw [Nat.mul_succ,Nat.mul_succ,← Nat.add_assoc]
    exact four_drift a _ _ mid
  have h : 2*B < X (n+1) 0 := by simpa only [X,Nat.mul_zero,Nat.add_zero] using high
  obtain ⟨p,e,m,c⟩ := descent X Y (2*B) (n+1) step n 0 (by omega) h
  refine ⟨p, ⟨e,m⟩, parity_cost Y _ p (guards_parity a s) n, ?_⟩
  simpa only [X,Nat.mul_zero,Nat.add_zero,d] using c

private theorem odd_lane (a : Nat → Nat) (t i : Nat)
    (side : ∀ j ≤ t, a (i+2*j) ≤ 1) :
    d a (2*t) i ≤ 1 := by
  induction t generalizing i with
  | zero => simpa only [Nat.mul_zero,Nat.add_zero,d] using side 0 (by omega)
  | succ t ih =>
    have left := ih i (fun j hj => side j (by omega))
    have right := ih (i+2) (fun j hj => by
      rw [show i+2+2*j=i+2*(j+1) by omega]
      exact side _ (by omega))
    rw [Nat.mul_succ]
    have := two a (2*t) i
    unfold absDiff at this
    omega

private theorem at_zero {p n} (move : Moves p n) : p 0 ≤ n := by
  have h (k : Nat) (hk : k ≤ n) : p 0 ≤ p k + k := by
    induction k with
    | zero => omega
    | succ k ih =>
      have := ih (by omega)
      have := move.2 k hk
      omega
  have := h n (Nat.le_refl _)
  rw [move.1] at this
  omega

/-- A deterministic test on the guard word alone. Every window pays
for the peak excess, and a surviving guard bit finishes the cone. -/
theorem guard_settle (a : Nat → Nat) (s n L A : Nat)
    (peak : ∀ j ≤ n+1+L, a (s+4*j) ≤ 2+A)
    (guard : ∀ j < n+1+L, a (s+4*j+2) ≤ 2)
    (side : ∀ k ≤ 4*(n+1+L), ¬ 2 ∣ k → a (s+k) ≤ 1)
    (cost : ∀ j ≤ L, ∀ p, Moves p n →
      A ≤ pathWeight (fun i => a (s+4*j+4*i+2)) p n)
    (marker : ∃ j < L, d (fun i => a (s+4*i+2)) (n+1) j % 2 = 1) :
    d a (4*(n+1+L)) s ≤ 1 := by
  have cap (u : Nat) (left : s ≤ u) (right : u ≤ s+4*L) : d a (4*(n+1)) u ≤ 2 := by
    by_cases first : 4 ∣ u-s
    · obtain ⟨j,hj⟩ := first
      rw [show u=s+4*j by omega]
      apply Nat.le_of_not_gt
      intro high
      obtain ⟨p,move,le,bill⟩ := guard_path a (s+4*j) n 1 (by
        intro i hi
        rw [show s+4*j+4*i+2=s+4*(j+i)+2 by omega]
        exact guard _ (by omega)) (by
        intro k hk odd
        rw [show s+4*j+k=s+(4*j+k) by omega]
        exact side _ (by omega) (by omega)) high
      have start := at_zero move
      have lo := cost j (by omega) p move
      have lv := peak (j+p 0) (by omega)
      have rv := peak (j+(p 0+1)) (by omega)
      rw [show s+4*j+4*p 0=s+4*(j+p 0) by omega,
          show s+4*j+4*(p 0+1)=s+4*(j+(p 0+1)) by omega] at bill
      omega
    · by_cases second : 2 ∣ u-s
      · apply ExploreLab.four_grid a 1 _ u (by omega)
        · intro k lk hk
          have p : u+k=s+4*((u+k-s)/4)+2 := by omega
          rw [p]
          exact guard _ (by omega)
        · intro k lk hk
          rw [show u+k=s+(u+k-s) by omega]
          exact side _ (by omega) (by omega)
      · have bound := odd_lane a (2*(n+1)) u (by
          intro j hj
          rw [show u+2*j=s+(u+2*j-s) by omega]
          exact side _ (by omega) (by omega))
        rw [show 2*(2*(n+1))=4*(n+1) by omega] at bound
        omega
  rw [Nat.mul_add,d_restart]
  apply ternary_marker _ _ _ cap
  obtain ⟨j,hj,odd⟩ := marker
  rw [← guards_parity] at odd
  have := cap (s+4*j+2) (by omega) (by omega)
  exact ⟨s+4*j+2,by omega,by omega,by omega⟩

end Conjecture.GuardDrift
