import Conjecture.Extremal

namespace Conjecture

/-- A cap together with its exact low bit. -/
def InParityBox (u x : Nat) : Prop := x ≤ u ∧ x % 2 = u % 2

def differenceCap (x y : Nat) : Nat := max (x - y%2) (y - x%2)

/-- The two adjacent differences share their middle input. -/
def tripleCap (x y z : Nat) : Nat :=
  min (differenceCap (differenceCap x y) (differenceCap y z)) (differenceCap x z)

/-- Exact image for three independently variable inputs. The common middle input
cannot be chosen separately in the two first differences. -/
theorem parityBox_two_step_image (x y z v : Nat) :
    InParityBox (tripleCap x y z) v ↔
      ∃ a b c, InParityBox x a ∧ InParityBox y b ∧ InParityBox z c ∧
        absDiff (absDiff a b) (absDiff b c) = v := by
  have boxDifference {x y a b : Nat} (hx : InParityBox x a) (hy : InParityBox y b) :
      InParityBox (differenceCap x y) (absDiff a b) := by
    rcases hx with ⟨hx,px⟩
    rcases hy with ⟨hy,py⟩
    unfold InParityBox differenceCap absDiff
    constructor <;> omega
  have dc (u w : Nat) : differenceCap u w = differenceCap w u := by
    unfold differenceCap; omega
  have tc (u w t : Nat) : tripleCap u w t = tripleCap t w u := by
    unfold tripleCap
    rw [dc u w, dc w t, dc u t, dc (differenceCap w u) (differenceCap t w)]
  have dp (u w : Nat) : differenceCap u w % 2 = (u%2+w%2)%2 := by
    have hp := (boxDifference (x:=u) (y:=w) ⟨Nat.le_refl _,rfl⟩ ⟨Nat.le_refl _,rfl⟩).2
    rw [absDiff_bit] at hp
    exact hp.symm
  have tp (u w t : Nat) : tripleCap u w t % 2 = (u%2+t%2)%2 := by
    have h₁ := dp (differenceCap u w) (differenceCap w t)
    rw [dp u w, dp w t] at h₁
    have h₂ := dp u t
    unfold tripleCap
    omega
  constructor
  · intro hv
    have oriented (u w t : Nat) (htu : t ≤ u) (hv : InParityBox (tripleCap u w t) v) :
        ∃ a b c, InParityBox u a ∧ InParityBox w b ∧ InParityBox t c ∧
          absDiff (absDiff a b) (absDiff b c) = v := by
      rcases hv with ⟨hv,hp⟩
      rw [tp] at hp
      have outside : v ≤ u - t%2 := by
        have := Nat.le_trans hv (Nat.min_le_right _ _)
        change v ≤ differenceCap u t at this
        unfold differenceCap at this
        omega
      by_cases hw : u ≤ w
      · refine ⟨v+t%2,w,t%2,?_,⟨Nat.le_refl _,rfl⟩,?_,?_⟩
        · unfold InParityBox; omega
        · unfold InParityBox; omega
        · unfold absDiff; omega
      by_cases hb : w%2 ≤ t%2
      · refine ⟨v+t%2,w%2,t%2,?_,?_,?_,?_⟩ <;> simp only [InParityBox, absDiff] <;> omega
      have hw1 : w%2 = 1 := by omega
      have ht0 : t%2 = 0 := by omega
      have uw : differenceCap u w = u-1 := by unfold differenceCap; omega
      have wt : differenceCap w t < u := by unfold differenceCap; omega
      have wtbit := dp w t
      have cut := Nat.le_trans hv (Nat.min_le_left _ _)
      change v ≤ differenceCap (differenceCap u w) (differenceCap w t) at cut
      rw [uw] at cut
      unfold differenceCap at cut
      have hvu : v + 2 ≤ u := by omega
      refine ⟨v+2,1,0,?_,?_,?_,?_⟩ <;> simp only [InParityBox, absDiff] <;> omega
    by_cases h : z ≤ x
    · exact oriented x y z h hv
    · rw [tc] at hv
      obtain ⟨c,b,a,hc,hb,ha,eq⟩ := oriented z y x (by omega) hv
      refine ⟨a,b,c,ha,hb,hc,?_⟩
      unfold absDiff at eq ⊢
      omega
  · rintro ⟨a,b,c,ha,hb,hc,rfl⟩
    have h₁ := boxDifference (boxDifference ha hb) (boxDifference hb hc)
    have h₂ := (boxDifference ha hc).1
    have fold : absDiff (absDiff a b) (absDiff b c) ≤ absDiff a c := by unfold absDiff; omega
    obtain ⟨hu,hp⟩ := h₁
    constructor
    · exact Nat.le_min.mpr ⟨hu,Nat.le_trans fold h₂⟩
    · rw [tp, hp, dp, dp, dp]
      omega

/-- A two-row abstraction with any initial caps. It reads only caps and parity
after initialization. Taking the minimum also retains all earlier improvements. -/
def coupledEnvelope (a cap : Nat → Nat) : Nat → Nat → Nat
  | 0, i => cap i
  | 1, i => max (cap i - bitRow a 0 (i+1)) (cap (i+1) - bitRow a 0 i)
  | s+2, i =>
    min (max (coupledEnvelope a cap (s+1) i - bitRow a (s+1) (i+1))
             (coupledEnvelope a cap (s+1) (i+1) - bitRow a (s+1) i))
        (max (coupledEnvelope a cap s i - bitRow a s (i+2))
             (coupledEnvelope a cap s (i+2) - bitRow a s i))

theorem coupledEnvelope_bounds (a cap : Nat → Nat) (s i : Nat)
    (hc : ∀ j, i ≤ j → j ≤ i+s → a j ≤ cap j) :
    d a s i ≤ coupledEnvelope a cap s i ∧
    coupledEnvelope a cap s i ≤ parityEnvelope a cap s i := by
  induction s using Nat.strongRecOn generalizing i with
  | ind s ih =>
    match s with
    | 0 => exact ⟨hc i (by omega) (by omega),Nat.le_refl _⟩
    | 1 =>
      exact ⟨le_parityEnvelope a cap 1 i hc,Nat.le_refl _⟩
    | s+2 =>
      have L := ih (s+1) (by omega) i (fun j h k => hc j h (by omega))
      have R := ih (s+1) (by omega) (i+1) (fun j h k => hc j (by omega) (by omega))
      have X := (ih s (by omega) i (fun j h k => hc j h (by omega))).1
      have Z := (ih s (by omega) (i+2) (fun j h k => hc j (by omega) (by omega))).1
      have cross : d a (s+2) i ≤ absDiff (d a s i) (d a s (i+2)) := by
        change absDiff (absDiff (d a s i) (d a s (i+1))) (absDiff (d a s (i+1)) (d a s (i+2))) ≤ _
        unfold absDiff
        omega
      rw [coupledEnvelope, parityEnvelope]
      constructor
      · apply Nat.le_min.mpr
        constructor
        · change absDiff (d a (s+1) i) (d a (s+1) (i+1)) ≤ _
          simp only [bitRow_exact, absDiff]
          omega
        · simp only [bitRow_exact]
          unfold absDiff at cross
          omega
      · omega

theorem coupledEnvelope_strict :
    let a := fun i : Nat => if i=1 then 3 else 1
    coupledEnvelope a a 2 0 = 0 ∧ parityEnvelope a a 2 0 = 2 := by decide

theorem gilbreath_of_coupled_envelope (cap : Nat → Nat)
    (hc : ∀ i, h1 i ≤ cap i)
    (certificate : ∀ s, coupledEnvelope h1 cap s 0 ≤ 1) : GilbreathConjecture :=
  gilbreath_iff_boundary.mpr fun s =>
    Nat.le_trans (coupledEnvelope_bounds h1 cap s 0 (fun j _ _ => hc j)).1 (certificate s)


/-- Interval arithmetic on both children, intersected with the bound supplied
by their shared parent one row further back. -/
def intervalCeiling (lo hi : Nat → Nat → Nat) : Nat → Nat → Nat
  | 0, i => max (hi 0 i - lo 0 (i+1)) (hi 0 (i+1) - lo 0 i)
  | r+1, i =>
    min (max (hi (r+1) i - lo (r+1) (i+1)) (hi (r+1) (i+1) - lo (r+1) i))
        (max (hi r i - lo r (i+2)) (hi r (i+2) - lo r i))

/-- Record an optional cap justified by an interior odd marker in an earlier
window. The displayed ceiling is rounded down to the output parity. -/
def MarkerClip (bits : Nat → Nat) (hi : Nat → Nat → Nat) (s i : Nat) : Prop :=
  ∃ r t M j, 0 < t ∧ r+t=s ∧ i ≤ j ∧ j ≤ i+t ∧
    (∀ k, i ≤ k → k ≤ i+t → hi r k ≤ M+1) ∧ bitRow bits r j = 1 ∧
    ((M+1)%2=0 ∨ hi r j ≤ M) ∧ M - ((M+bitRow bits s i)%2) ≤ hi s i

/-- A certificate has only as many columns and rows as the finite triangle
needs. Every check reads certificate entries or input bits. -/
def CoupledCertificate (bits : Nat → Nat) (lo hi : Nat → Nat → Nat) (last stop : Nat) : Prop :=
  ∀ r i, r < stop → i+(r+1) ≤ last →
    lo (r+1) i ≤ max (bitRow bits (r+1) i)
        (max (lo r i - hi r (i+1)) (lo r (i+1) - hi r i)) ∧
    (intervalCeiling lo hi r i ≤ hi (r+1) i ∨ MarkerClip bits hi (r+1) i)

def FitsInputs (a bits : Nat → Nat) (lo hi : Nat → Nat → Nat) (last : Nat) : Prop :=
  ∀ i, i ≤ last → lo 0 i ≤ a i ∧ a i ≤ hi 0 i ∧ a i%2 = bits i%2

/-- A single finite table encloses all simultaneous choices in the input boxes
at every enclosed site, even when the choices are made adversarially. -/
theorem coupledCertificate_sound {bits : Nat → Nat} {lo hi : Nat → Nat → Nat} {last stop : Nat}
    (cert : CoupledCertificate bits lo hi last stop) {a : Nat → Nat}
    (input : FitsInputs a bits lo hi last) (s i : Nat) (hs : s ≤ stop) (hsize : i+s ≤ last) :
    lo s i ≤ d a s i ∧ d a s i ≤ hi s i := by
  have colour (t j : Nat) (hj : j+t ≤ last) : bitRow bits t j = d a t j % 2 := by
    induction t generalizing j with
    | zero => exact (input j (by omega)).2.2.symm
    | succ t ih =>
      rw [bitRow, d, absDiff_bit, ih j (by omega), ih (j+1) (by omega)]
  induction s using Nat.strongRecOn generalizing i with
  | ind s ih =>
    cases s with
    | zero => exact ⟨(input i (by omega)).1,(input i (by omega)).2.1⟩
    | succ r =>
      obtain ⟨low, high⟩ := cert r i (by omega) (by omega)
      have L := ih r (by omega) i (by omega) (by omega)
      have R := ih r (by omega) (i+1) (by omega) (by omega)
      refine ⟨?_,?_⟩
      · rw [colour (r+1) i hsize] at low
        change lo (r+1) i ≤ absDiff (d a r i) (d a r (i+1))
        change lo (r+1) i ≤ max (absDiff (d a r i) (d a r (i+1)) % 2) _ at low
        unfold absDiff at low ⊢
        omega
      · rcases high with hraw | hmarker
        · apply Nat.le_trans _ hraw
          have hnear : d a (r+1) i ≤ max (hi r i - lo r (i+1)) (hi r (i+1) - lo r i) := by
            change absDiff (d a r i) (d a r (i+1)) ≤ _
            unfold absDiff
            omega
          cases r with
          | zero => exact hnear
          | succ r =>
            have X := ih r (by omega) i (by omega) (by omega)
            have Z := ih r (by omega) (i+2) (by omega) (by omega)
            refine Nat.le_min.mpr ⟨hnear,?_⟩
            change absDiff (absDiff (d a r i) (d a r (i+1)))
              (absDiff (d a r (i+1)) (d a r (i+2))) ≤ _
            unfold absDiff
            omega
        · obtain ⟨q,t,M,j,ht,hqt,hj,hjt,bounds,odd,smaller,rounded⟩ := hmarker
          have hq : q < r+1 := by omega
          have hcell (k : Nat) (hl : i ≤ k) (hk : k ≤ i+t) := (ih q hq k (by omega) (by omega)).2
          have hb := hcell j hj hjt
          have hbj := bounds j hj hjt
          rw [colour q j (by omega)] at odd
          have inside : d a q j < M+1 := by rcases smaller with even | small <;> omega
          have hcap := interior_marker (d a q) t i (M+1)
            (fun k hl hk => Nat.le_trans (hcell k hl hk) (bounds k hl hk))
            ⟨j,hj,hjt,by omega,inside⟩
          rw [← d_restart, hqt] at hcap
          rw [colour (r+1) i hsize] at rounded
          omega

theorem simultaneous_binary_prefix {bits : Nat → Nat} {lo hi : Nat → Nat → Nat} {last stop : Nat}
    (cert : CoupledCertificate bits lo hi last stop)
    (early : ∀ s, s < stop → s ≤ last → hi s 0 ≤ 1)
    (settled : ∀ i, i+stop ≤ last → hi stop i ≤ 1) :
    ∀ a, FitsInputs a bits lo hi last → ∀ s, s ≤ last → d a s 0 ≤ 1 := by
  intro a input s hs
  by_cases pre : s < stop
  · exact Nat.le_trans (coupledCertificate_sound cert input s 0 (by omega) (by omega)).2
      (early s pre hs)
  · have bound : s = stop+(s-stop) := by omega
    conv => lhs; rw [bound, d_restart]
    apply binary_cone
    intro j _ hj
    have hjs : j+stop ≤ last := by omega
    exact Nat.le_trans (coupledCertificate_sound cert input stop j (Nat.le_refl _) hjs).2
      (settled j hjs)

end Conjecture
