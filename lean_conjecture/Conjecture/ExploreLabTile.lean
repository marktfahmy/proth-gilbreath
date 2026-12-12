import Conjecture.Extremal

namespace Conjecture.ExploreLab

private def stepB (x b y : Nat) := absDiff (absDiff x b) (absDiff b y)
private def turn (x : Nat) := absDiff x 1

private theorem sw (x b y : Nat) : stepB x b y = stepB y b x := by
  unfold stepB absDiff
  omega

private theorem eqEnds (x b : Nat) : stepB x b x = 0 := by
  unfold stepB absDiff
  omega

private theorem oneEnd {b : Nat} (x : Nat) (hb : b ≤ 1) :
    stepB x b 1 = turn x := by
  unfold stepB turn absDiff
  omega

private theorem oneLeft {b : Nat} (x : Nat) (hb : b ≤ 1) :
    stepB 1 b x = turn x := (sw _ _ _).trans (oneEnd x hb)

private theorem bitStep {x y : Nat} (m : Nat) (hx : x ≤ 1) (hy : y ≤ 1) :
    stepB x m y = absDiff x y := by
  unfold stepB absDiff
  omega

private theorem bitPair {x y : Nat} (hx : x ≤ 1) (hy : y ≤ 1) :
    absDiff x y ≤ 1 := by
  unfold absDiff
  omega

private theorem knockTurn {x : Nat} (h : x ≤ 1) (b m : Nat) :
    stepB (stepB 0 x m) b (turn m) = 1 := by
  unfold stepB turn absDiff
  omega

private theorem crossOne {x y : Nat} (hx : x ≤ 1) (hy : y ≤ 1) (m : Nat) :
    turn (stepB (stepB 0 x m) (absDiff x y) (stepB 0 y m)) = 1 := by
  have hk (z : Nat) (hz : z ≤ 1) :
      absDiff (stepB 0 z m) 1 = turn m ∨ absDiff (stepB 0 z m) 1 = turn (turn (turn m)) := by
    unfold stepB turn absDiff
    omega
  by_cases h : x = y
  · subst y
    rw [eqEnds]
    rfl
  have e : absDiff x y = 1 := by unfold absDiff; omega
  rw [e]
  have a := hk x hx
  have b := hk y hy
  have symm : absDiff 1 (stepB 0 y m) = absDiff (stepB 0 y m) 1 := by unfold absDiff; omega
  change turn (absDiff (absDiff (stepB 0 x m) 1) (absDiff 1 (stepB 0 y m))) = 1
  rw [symm]
  rcases a with a | a <;> rcases b with b | b <;> rw [a,b] <;> unfold turn absDiff <;> omega

private def box (a b c p q : Nat) :=
  stepB (stepB a p b) (absDiff p q) (stepB b q c)

private theorem flatBox {x y z : Nat} (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1) (m : Nat) :
    box (stepB 0 x m) (stepB 0 y m) (stepB 0 z m) (absDiff x y) (absDiff y z) = 0 := by
  unfold box
  by_cases h : x = z
  · subst z
    have he : absDiff x y = absDiff y x := by unfold absDiff; omega
    rw [← he, sw (stepB 0 y m) _ (stepB 0 x m), eqEnds]
  have e : absDiff (absDiff x y) (absDiff y z) = 1 := by unfold absDiff; omega
  rw [e]
  have h1 := crossOne hx hy m
  have h2 := crossOne hy hz m
  change turn _ = 1 at h1 h2
  have symm (t : Nat) : absDiff 1 t = turn t := by unfold turn absDiff; omega
  change absDiff (turn _) (absDiff 1 _) = 0
  rw [symm,h1,h2]
  rfl

private def panel (a b c e f p q r s : Nat) :=
  box (box a b c p q) (box b c e q r) (box c e f r s)
    (absDiff (absDiff p q) (absDiff q r)) (absDiff (absDiff q r) (absDiff r s))

private theorem panelRev (a b c e f p q r s : Nat) :
    panel a b c e f p q r s = panel f e c b a s r q p := by
  have symm (x y : Nat) : absDiff x y = absDiff y x := by unfold absDiff; omega
  have flip (x y z u v : Nat) : box x y z u v = box z y x v u := by
    unfold box
    rw [sw x, sw y v z, sw (stepB y u x), symm u]
  unfold panel
  rw [flip, flip c e f, flip b c e, flip a b c, symm p q, symm q r, symm r s,
    symm (absDiff r q) (absDiff s r), symm (absDiff q p) (absDiff r q)]

private theorem panelEdge {u v p q r s : Nat} (h : Nat) (hu : u ≤ 1) (hv : v ≤ 1)
    (hp : p ≤ 1) (hq : q ≤ 1) (hr : r ≤ 1) (hs : s ≤ 1) :
    panel u (h*u) (h*u) u v p q r s = absDiff u v := by
  have hx := bitPair hp hq
  have hy := bitPair hq hr
  have hz := bitPair hr hs
  have ht := bitPair (bitPair hx hy) (bitPair hy hz)
  unfold panel
  rcases (by omega : u = 0 ∨ u = 1) with h0 | h0 <;>
    rcases (by omega : v = 0 ∨ v = 1) with h1 | h1 <;> subst u v <;>
    simp only [Nat.mul_zero, Nat.mul_one]
  · unfold box
    simp only [eqEnds]
    rfl
  · unfold box
    have z : turn 0 = 1 := rfl
    simp only [eqEnds,oneEnd _ hs,oneEnd _ hz,oneEnd _ (bitPair hy hz),oneEnd _ ht,z]
    rfl
  · unfold box
    have z : turn 0 = 1 := rfl
    simp only [oneLeft _ hp,eqEnds,oneEnd _ hr,oneLeft _ hs,z]
    rw [sw (turn h) (absDiff p q),oneEnd (turn h) hz,knockTurn hy,
      oneEnd _ ht,crossOne hx hy]
    rfl
  · unfold box
    simp only [oneLeft _ hp,eqEnds,oneEnd _ hr]
    rw [sw (turn h) (absDiff p q),sw (turn h) (absDiff r s)]
    exact flatBox hx hy hz (turn h)

private def lower (h : Nat) := turn (turn (turn (turn h)))

private theorem panelMid {u v p q r s : Nat} (h : Nat) (hu : u ≤ 1) (hv : v ≤ 1)
    (hp : p ≤ 1) (hq : q ≤ 1) (hr : r ≤ 1) (hs : s ≤ 1) :
    panel (h*u) (h*u) u v (h*v) p q r s = lower h * absDiff u v := by
  have hx := bitPair hp hq
  have hy := bitPair hq hr
  have hz := bitPair hr hs
  have ht := bitPair (bitPair hx hy) (bitPair hy hz)
  have z : turn 0 = 1 := rfl
  have od : absDiff 0 1 = 1 := rfl
  have ed : absDiff 1 0 = 1 := rfl
  have sm (x : Nat) : absDiff x x = 0 := by simp [absDiff]
  unfold panel
  rcases (by omega : u = 0 ∨ u = 1) with h0 | h0 <;>
    rcases (by omega : v = 0 ∨ v = 1) with h1 | h1 <;> subst u v <;>
    simp only [Nat.mul_zero, Nat.mul_one, od, ed, sm]
  · unfold box
    simp only [eqEnds]
  · unfold box
    simp only [eqEnds,oneEnd _ hr,z,oneLeft _ hs,oneEnd _ hy,oneLeft _ hz,
      oneEnd _ (bitPair hx hy),oneLeft _ (bitPair hy hz),oneLeft _ ht]
    rfl
  · unfold box
    simp only [eqEnds,oneEnd _ hq,oneLeft _ hr,z,oneEnd _ hy,oneLeft _ hz,
      oneEnd _ (bitPair hy hz)]
    rw [knockTurn hx,oneLeft _ ht]
    rfl
  · unfold box
    simp only [eqEnds,oneEnd _ hq,oneLeft _ hs]
    rw [sw (turn h) (absDiff q r)]
    exact flatBox hx hy hz (turn h)

private theorem readTwo (a : Nat → Nat) (t i : Nat) :
    d a (t+2) i = stepB (d a t i) (d a t (i+1)) (d a t (i+2)) := rfl

private theorem readFour (a : Nat → Nat) (t i : Nat)
    (hp : d a t (i+1) ≤ 1) (hq : d a t (i+3) ≤ 1) :
    d a (t+4) i = box (d a t i) (d a t (i+2)) (d a t (i+4))
      (d a t (i+1)) (d a t (i+3)) := by
  rw [readTwo a (t+2),readTwo a t i,readTwo a t (i+1),readTwo a t (i+2),
    bitStep _ hp hq]
  rfl

private theorem readPanel (a : Nat → Nat) (i : Nat)
    (hp : a (i+1) ≤ 1) (hq : a (i+3) ≤ 1)
    (hr : a (i+5) ≤ 1) (hs : a (i+7) ≤ 1) :
    d a 8 i = panel (a i) (a (i+2)) (a (i+4)) (a (i+6)) (a (i+8))
      (a (i+1)) (a (i+3)) (a (i+5)) (a (i+7)) := by
  have odd (j : Nat) (h : a j ≤ 1) (g : a (j+2) ≤ 1) (e : a (j+4) ≤ 1) :
      d a 4 j = absDiff (absDiff (a j) (a (j+2))) (absDiff (a (j+2)) (a (j+4))) := by
    rw [readTwo a 2,readTwo a 0 j,readTwo a 0 (j+2)]
    change stepB (stepB (a j) _ (a (j+2))) _ (stepB (a (j+2)) _ (a (j+4))) = _
    rw [bitStep _ h g,bitStep _ g e]
    exact bitStep _ (bitPair h g) (bitPair g e)
  have l := odd (i+1) hp hq hr
  have r := odd (i+3) hq hr hs
  have p : d a 4 (i+1) ≤ 1 := l ▸ bitPair (bitPair hp hq) (bitPair hq hr)
  have q : d a 4 (i+3) ≤ 1 := r ▸ bitPair (bitPair hq hr) (bitPair hr hs)
  rw [readFour a 4 i p q,l,r,readFour a 0 i hp hq,readFour a 0 (i+2) hq hr,
    readFour a 0 (i+4) hr hs]
  rfl

/-- The odd positions may independently carry any bits. On even positions
each group of four is either zero or the block 1,H,H,1. -/
def Tiles (a : Nat → Nat) (H : Nat) (x : Nat → Nat) : Prop :=
  (∀ i, a (2*i+1) ≤ 1) ∧ ∀ j, x j ≤ 1 ∧ a (8*j) = x j ∧
    a (8*j+2) = H*x j ∧ a (8*j+4) = H*x j ∧ a (8*j+6) = x j

private theorem oddRow (a : Nat → Nat) (odd : ∀ i, a (2*i+1) ≤ 1) (k i : Nat) :
    d a (2*k) (2*i+1) ≤ 1 := by
  induction k generalizing i with
  | zero => exact odd i
  | succ k ih =>
    rw [Nat.mul_succ,readTwo,bitStep _ (ih i) (show d a (2*k) (2*i+1+2) ≤ 1 by
      rw [show 2*i+1+2 = 2*(i+1)+1 by omega]
      exact ih (i+1))]
    exact bitPair (ih i) (by rw [show 2*i+1+2 = 2*(i+1)+1 by omega]; exact ih (i+1))

private theorem evolve {a x : Nat → Nat} {H : Nat} (h : Tiles a H x) :
    Tiles (d a 8) (lower H) (d x 1) := by
  refine ⟨oddRow a h.1 4, ?_⟩
  intro j
  obtain ⟨u,a₀,a₂,a₄,a₆⟩ := h.2 j
  have r := h.2 (j+1)
  rw [Nat.mul_succ] at r
  obtain ⟨v,b₀,b₂,b₄,b₆⟩ := r
  have odd (n : Nat) (hn : n % 2 = 1) : a (8*j+n) ≤ 1 := by
    rw [show 8*j+n = 2*(4*j+n/2)+1 by omega]
    exact h.1 _
  have p := odd 1 (by decide)
  have q := odd 3 (by decide)
  have r := odd 5 (by decide)
  have s := odd 7 (by decide)
  have t := odd 9 (by decide)
  have w := odd 11 (by decide)
  have y := odd 13 (by decide)
  refine ⟨bitPair u v, ?_, ?_, ?_, ?_⟩
  · rw [readPanel a _ p q r s,a₀,a₂,a₄,a₆,b₀]
    exact panelEdge H u v p q r s
  · rw [readPanel a (8*j+2) q r s t,a₂,a₄,a₆,b₀,b₂]
    exact panelMid H u v q r s t
  · rw [readPanel a (8*j+4) r s t w,a₄,a₆,b₀,b₂,b₄,panelRev,
      panelMid H v u w t s r]
    have symm : absDiff (x (j+1)) (x j) = absDiff (x j) (x (j+1)) := by
      unfold absDiff; omega
    rw [symm]
    rfl
  · rw [readPanel a (8*j+6) s t w y,a₆,b₀,b₂,b₄,b₆,panelRev,
      panelEdge H v u y w t s]
    change absDiff (x (j+1)) (x j) = absDiff (x j) (x (j+1))
    unfold absDiff; omega

/-- One encoded step takes eight rows and four reflections about one. -/
def cooled (H : Nat) : Nat → Nat
  | 0 => H
  | k + 1 => lower (cooled H k)

/-- The complete encoded evolution, allowing an independent bit at each
odd position and any binary sequence of tile presences. -/
theorem tile_evolution {a x : Nat → Nat} {H : Nat} (h : Tiles a H x) (k : Nat) :
    Tiles (d a (8*k)) (cooled H k) (d x k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have e : d a (8*(k+1)) = d (d a (8*k)) 8 := by
      funext i
      rw [Nat.mul_succ,d_restart]
    rw [e]
    exact evolve ih

/-- Excess over one decreases by exactly four per encoded step until gone. -/
theorem tile_loss (H k : Nat) : cooled H k - 1 = H - (4*k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h (m : Nat) : turn m - 1 = m - 2 := by unfold turn absDiff; omega
    have z (m : Nat) : lower m - 1 = m - 5 := by
      unfold lower
      have a := h m
      have b := h (turn m)
      have c := h (turn (turn m))
      have e := h (turn (turn (turn m)))
      omega
    rw [cooled,z]
    omega

/-- Uniform binary settlement in linear time. -/
theorem tile_settle {a x : Nat → Nat} {H : Nat} (h : Tiles a H x) (k : Nat)
    (large : H ≤ 4*k+1) (i : Nat) : d a (8*k) i ≤ 1 := by
  obtain ⟨odd,even⟩ := tile_evolution h k
  have cap : cooled H k ≤ 1 := by have := tile_loss H k; omega
  have u := odd (i/2)
  obtain ⟨bit, e₀,e₂,e₄,e₆⟩ := even (i/8)
  have prod := Nat.mul_le_mul cap bit
  rcases (by omega : i = 2*(i/2)+1 ∨ i = 8*(i/8) ∨ i = 8*(i/8)+2 ∨
    i = 8*(i/8)+4 ∨ i = 8*(i/8)+6) with hi | hi | hi | hi | hi
  · rw [hi]; exact u
  · rw [hi,e₀]; exact bit
  · rw [hi,e₂]; exact prod
  · rw [hi,e₄]; exact prod
  · rw [hi,e₆]; exact bit

/-- An arbitrary binary word of large pulses, each with unit guards
two places away on either side, enters the tile dynamics in two rows. -/
theorem pulse_tiles (a x : Nat → Nat) (H : Nat)
    (odd : ∀ i, a (2*i+1) ≤ 1)
    (even : ∀ j, x j ≤ 1 ∧ a (8*j) = 0 ∧ a (8*j+2) = x j ∧
      a (8*j+4) = H*x j ∧ a (8*j+6) = x j) :
    Tiles (d a 2) (absDiff H 1) x := by
  refine ⟨oddRow a odd 1,?_⟩
  intro j
  obtain ⟨bit,z,l,m,r⟩ := even j
  have z' := (even (j+1)).2.1
  rw [Nat.mul_succ] at z'
  have p : a (8*j+3) ≤ 1 := by
    rw [show 8*j+3 = 2*(4*j+1)+1 by omega]
    exact odd _
  have q : a (8*j+5) ≤ 1 := by
    rw [show 8*j+5 = 2*(4*j+2)+1 by omega]
    exact odd _
  refine ⟨bit,?_,?_,?_,?_⟩
  · rw [readTwo a 0]
    change stepB (a _) _ (a _) = _
    rw [z,l,bitStep _ (by decide : 0 ≤ 1) bit]
    unfold absDiff; omega
  · rw [readTwo a 0]
    change stepB (a _) (a _) (a _) = _
    rw [l,m]
    rcases (by omega : x j = 0 ∨ x j = 1) with e | e
    · rw [e,Nat.mul_zero,Nat.mul_zero,eqEnds]
    · rw [e,Nat.mul_one,Nat.mul_one,oneLeft H p]; rfl
  · rw [readTwo a 0]
    change stepB (a _) (a _) (a _) = _
    rw [m,r]
    rcases (by omega : x j = 0 ∨ x j = 1) with e | e
    · rw [e,Nat.mul_zero,Nat.mul_zero,eqEnds]
    · rw [e,Nat.mul_one,Nat.mul_one,oneEnd H q]; rfl
  · rw [readTwo a 0]
    change stepB (a _) _ (a _) = _
    rw [r,z',bitStep _ bit (by decide : 0 ≤ 1)]
    unfold absDiff; omega

end Conjecture.ExploreLab

