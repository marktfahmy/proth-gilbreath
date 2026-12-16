import Conjecture.TurnMatrix

namespace Conjecture.TurnTileRank
open TurnSpan TurnMatrix TurnPairs

def filterRow (t : Nat) (a : Vec) := d a t

theorem linear (a b : Vec) (r i : Nat) :
    d (add a b) r i % 2 = (d a r i + d b r i)%2 := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih =>
    simp only [d,absDiff_bit, ih, Nat.add_mod (absDiff _ _) (absDiff _ _) 2]
    omega

theorem filtered {a : Vec} {B t : Nat} {gs : List Vec}
    (h : Gen (B+t) gs a) :
    Gen B (gs.map (filterRow t)) (filterRow t a) := by
  induction gs generalizing a with
  | nil =>
    obtain ⟨y,e,s⟩ := h
    simp [codes] at e
    subst y
    have van (l i : Nat) (fit : i+l<B+t) : d a l i%2=0 := by
      induction l generalizing i with
      | zero => exact s i (by omega)
      | succ l ih =>
        rw [d, absDiff_bit,ih i (by omega),ih (i+1) (by omega)]
    exact zero _ _ _ (fun i hi => van t i (by omega))
  | cons g gs ih =>
    rw [List.map_cons]
    rcases peel h with e|e
    · exact (ih e).weaken _
    · apply ((ih e).includeHead (filterRow t g)).eqv
      intro i _
      unfold add filterRow
      have eq := linear g a t i
      unfold add at eq
      omega

theorem translate (a : Vec) (r t x i : Nat) :
    d (restrictRow a r x) t i = d a (r+t) (x+i) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih => rw [d,ih,ih,← Nat.add_assoc r t 1,d,Nat.add_assoc x i 1]

-- Each listed generator describes a B+δ subword beginning on a grid line
-- and lying wholly in the base at order r of the cone with vertex (t,p t).
def Base (f p : Vec) (B r t δ : Nat) (gs : List Vec) :=
  ∀ j, p t ≤ j*B → j*B+B+δ+r ≤ p t+t+1 →
    Gen (B+δ) gs (restrictRow f r (j*B))

theorem slots {f p : Vec} {B r t δ : Nat} (js : List Nat)
    (h : ∀ x, p t ≤ x → x+r≤p t+t → d f r x%2=1 → x%B∈js)
    (size : δ<B) :
    Base f p B r t δ ((js++js.map (fun i => B+i)).map spike) := by
  intro j lo hi
  apply coordinates
  intro i fit odd
  have h₁ := h (j*B+i) (by omega) (by omega) odd
  rw [Nat.add_comm,Nat.add_mul_mod_self_right] at h₁
  rw [List.mem_append]
  by_cases sm : i<B
  · exact Or.inl (by rwa [Nat.mod_eq_of_lt sm] at h₁)
  · rw [← Nat.sub_add_cancel (Nat.le_of_not_gt sm), Nat.add_mod_right,
      Nat.mod_eq_of_lt (show i-B<B by omega)] at h₁
    exact Or.inr (List.mem_map.mpr ⟨i-B,h₁,by omega⟩)

theorem aligned {f p : Vec} {B r t : Nat} (js : List Nat)
    (h : ∀ x, p t ≤ x → x+r≤p t+t → d f r x%2=1 → x%B∈js) :
    Base f p B r t 0 (js.map spike) := by
  intro j lo hi
  apply coordinates
  intro i fit odd
  have h₁ := h (j*B+i) (by omega) (by omega) odd
  rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (show i<B by omega)] at h₁
  exact h₁

-- Advance first by δ and then by an arbitrary number of strides.
theorem advance {f p : Vec} {w r t δ : Nat} {gs : List Vec}
    (base : Base f p (2^w) r t δ gs)
    (j m : Nat) (lo : p t ≤ j*2^w)
    (hi : j*2^w+2^w+(r+δ+m*2^w) ≤ p t+t+1) :
    Gen (2^w) (gs.map (filterRow δ))
      (restrictRow f (r+δ+m*2^w) (j*2^w)) := by
  have pos : 0<2^w := Nat.pow_pos (by decide)
  induction m generalizing j with
  | zero =>
    have g := filtered (base j lo (by simp at hi; omega))
    apply g.eqv
    intro i _
    unfold filterRow
    rw [translate]
    simp [restrictRow]
  | succ m ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc (r+δ)] at hi ⊢
    have a := ih j lo (by omega)
    have b := ih (j+1) (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega)
    rw [Nat.succ_mul] at b
    exact (a.xor b).eqv (fun i hi => (jump f _ w _ i hi).symm)

theorem packet {f p : Vec} {w r t δ k : Nat} {gs : List Vec}
    (flow : Flow p) (base : Base f p (2^w) r t δ gs)
    (div : 2^w ∣ r+δ) (small : δ<2^w) (lo : r≤k*2^w) (hi : (k+2)*2^w-2≤t) :
    Gen (2^w) (gs.map (filterRow δ)) (block f (2^w) k (corner p (2^w) k)) := by
  let B := 2^w
  have pos : 0<B := Nat.pow_pos (by decide)
  have a := edges p B k pos
  have b := span flow ((k+2)*B-2) t hi
  have upper : corner p B k*B+B+k*B ≤ p t+t+1 := by
    rw [Nat.add_mul, Nat.mul_comm 2 B] at a b
    change (k+2)*B-2≤t at hi
    rw [Nat.add_mul] at hi
    omega
  obtain ⟨l,e⟩ := div
  rw [Nat.mul_comm] at e
  have h : l≤k := by
    apply Nat.le_of_not_gt
    intro ne
    have := Nat.mul_le_mul_right B (Nat.succ_le_of_lt ne)
    rw [Nat.succ_mul] at this
    unfold B at *
    omega
  obtain ⟨m,hk⟩ := Nat.exists_eq_add_of_le h
  have eq : k*B = r+δ+m*B := by rw [hk,Nat.add_mul,e]
  have z := advance base (corner p B k) m (by change p t ≤ corner p B k * B; omega) (by rw [← eq]; exact upper)
  unfold block
  rw [← eq] at z
  exact z

end Conjecture.TurnTileRank
