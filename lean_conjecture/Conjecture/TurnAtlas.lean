import Conjecture.TurnTileRank

namespace Conjecture.TurnAtlas
open TurnSpan TurnMatrix TurnTileRank TurnPairs ExploreNewton

-- [a,e) in sign orders. Each tile has its own base space.
inductive Tiles (f p : Vec) (w a : Nat) : Nat → Nat → Prop where
| nil : Tiles f p w a a 0
| step {r t δ h : Nat} (prev : Tiles f p w a r h) (rt : r≤t)
    (fit : δ<2^w) (aligned : 2^w ∣ r+δ) (gs : List Vec)
    (base : Base f p (2^w) r t δ gs) :
    Tiles f p w a (t+1) (h+gs.length+2)

def picked (f p : Vec) (B k : Nat) := block f B k (corner p B k)

theorem crossing (B k t : Nat) (pos : 0<B) (lo : k*B≤t)
    (hi : t<(k+2)*B-2) : k=t/B ∨ k=t/B-1 := by
  have h := Nat.mod_add_div t B
  have e := Nat.mod_lt t pos
  rw [Nat.mul_comm B] at h
  have l := (Nat.le_div_iff_mul_le pos).mpr lo
  have u : t/B < k+2 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=B)
    omega
  omega

theorem assemble {f p : Vec} {w a e h : Nat}
    (flow : Flow p) (tiles : Tiles f p w a e h) :
    ∃ gs : List Vec, gs.length=h ∧
      ∀ k, a≤k*2^w → k*2^w<e → Gen (2^w) gs (picked f p (2^w) k) := by
  induction tiles with
  | nil => exact ⟨[],rfl,fun _ l u => False.elim (by omega)⟩
  | @step r t δ h prev rt fit al gs base ih =>
    obtain ⟨ls,len,old⟩ := ih
    let B := 2^w
    let V := picked f p B
    let all := V (t/B)::V (t/B-1)::(ls++gs.map (filterRow δ))
    refine ⟨all,by simp [all,len,Nat.add_assoc],?_⟩
    intro k l u
    change Gen B all (V k)
    by_cases done : k*B<r
    · apply (old k l done).extend
      intro g mem
      simp [all,mem]
    by_cases endpt : (k+2)*B-2≤t
    · apply (packet flow base al fit (Nat.le_of_not_gt done) endpt).extend
      intro g mem
      unfold all
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ mem))
    rcases crossing B k t (Nat.pow_pos (by decide)) (Nat.le_of_lt_succ u)
      (Nat.lt_of_not_ge endpt) with eq|eq <;> apply member <;> rw [eq] <;> simp [all]

-- Explicit dictionary for every complete aligned block, with a whole
-- initial segment of degrees discarded before measuring any rank.
theorem dictionary {f p : Vec} {w b n e h : Nat} (flow : Flow p)
    (endpt : p ((n+2)*2^w-2)=0) (fit : n*2^w<e)
    (tiles : Tiles f p w (2^b*2^w) e h) :
    ∃ lib : List Vec, lib.length=2^b*2^h ∧
      ∀ j, j≤n → ∃ v∈lib, Same (2^w) (block f (2^w) 0 j) v := by
  obtain ⟨gs,len,obs⟩ := assemble flow tiles
  have pos : 0<2^w := Nat.pow_pos (by decide)
  have mv : Moves (corner p (2^w)) n := by
    have bound := edges p (2^w) n pos
    rw [endpt] at bound
    refine ⟨?_,fun i _ => moves flow _ pos i⟩
    apply Nat.eq_zero_of_le_zero
    apply Nat.le_of_not_gt
    intro nz
    have := Nat.le_mul_of_pos_left (2^w) nz
    omega
  refine ⟨book f (2^w) (2^b) gs,by rw [size,len],?_⟩
  apply compression mv
  intro k l u
  exact obs k (Nat.mul_le_mul_right _ l)
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ u) fit)

open TurnLanes RecordLoss

theorem prime_dictionary {s w b n h : Nat}
    (whole : (n+1)*2^w≤s+2) (final : s+2<(n+2)*2^w)
    (tiles : Tiles primeColor (route s) w (2^b*2^w) (s+2) h) :
    ∃ lib : List Vec, lib.length=2^b*2^h ∧
      ∀ j, j≤n → ∃ v∈lib, Same (2^w) (fun i => primeColor (j*2^w+i)) v := by
  have pos : 0<2^w := Nat.pow_pos (by decide)
  have e : route s ((n+2)*2^w-2)=0 := by
    unfold route TurnCertificate.extend
    have := pathColumn_fit h1 s ((n+2)*2^w-2-1)
    omega
  rw [Nat.succ_mul] at whole
  obtain ⟨lib,len,cover⟩ := dictionary (flow s) e (by omega) tiles
  refine ⟨lib,len,?_⟩
  intro j hj
  obtain ⟨v,mem,rep⟩ := cover j hj
  exact ⟨v,mem,fun i hi => by simpa [block,restrictRow,d] using rep i hi⟩

-- Transfer an integer base certificate to the corresponding sign tile.
theorem half_base {s r t w δ : Nat} {gs : List Vec}
    (h : Base h1 (pathColumn h1 s) (2^w) r t δ gs) :
    Base primeColor (route s) (2^w) (r+1) (t+1) δ gs := by
  intro j l u
  rw [show route s (t+1)=pathColumn h1 s t by rfl] at u
  have z := h j l (by omega)
  apply z.eqv
  intro i _
  exact color (r+1) _ (by omega)

end Conjecture.TurnAtlas
