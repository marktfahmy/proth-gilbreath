import Conjecture.EastScarcity
import Conjecture.Obstructions

namespace Conjecture.LeftZeros
open RootLyapunov EastCompression

def holes (a : Nat → Nat) (L r : Nat) := total (fun j => if d a r j = 0 then 1 else 0) (L+1)

/-- In an interval taking only two values including zero, the positive
sites at a later depth need zeros in their base intervals. -/
theorem pair {a : Nat → Nat} {s i r k L : Nat}
    (fit : i+s ≤ r+L) (later : r < k) (low : k ≤ s) (cap : Level a i s r) :
    s-k+1 ≤ holes a L k + (k-r+1)*holes a L r := by
  let w := fun j => if i ≤ j ∧ j+k ≤ i+s ∧ 0 < d a k j then 1 else 0
  have up : total w (L+1) ≤ (k-r+1)*holes a L r := by
    unfold holes
    rw [← scale]
    apply Persistence.cover 0 _ 0 _ _ w (fun j x => j ≤ x ∧ x+r ≤ j+k ∧ d a r x = 0)
    · intro j _ _
      unfold w; split <;> omega
    · intro j a' b p
      have pos : i ≤ j ∧ j+k ≤ i+s ∧ 0 < d a k j := by
        unfold w at p
        split at p <;> first | assumption | omega
      apply Classical.byContradiction
      intro bad
      have all (x : Nat) (l : j ≤ x) (u : x ≤ j+(k-r-1)+1) : d a r x = d a s i :=
        ((binary (by omega) cap).2 x (by omega) (by omega)).resolve_left
          (fun e => bad ⟨x,by omega,by omega,l,by omega,e⟩)
      have nil := Obstruction.constant_erosion (a:=d a r) (k-r-1) j (d a s i) all
      rw [← d_restart,show r+(k-r-1+1)=k by omega] at nil
      omega
    · intro x _ _ j y _ l _ _ _ p q
      rw [ite_eq_left q.2.2,Nat.mul_one]
      have := q.1
      have := p.2.1
      omega
  let digit := fun j => if d a k j = 0 then 1 else 0
  have span (n : Nat) : min n (i+s-k+1)-i ≤ total digit n + total w n := by
    induction n with
    | zero => omega
    | succ n ih =>
      have price : min (n+1) (i+s-k+1)-i ≤ (min n (i+s-k+1)-i)+digit n+w n := by
        unfold digit w
        split <;> split <;> omega
      unfold total at *
      rw [sumRange, Nat.zero_add]
      conv => rhs; rhs; rw [sumRange,Nat.zero_add]
      omega
  have z' := span (L+1)
  change s-k+1 ≤ total digit (L+1) + _
  omega

private theorem triple (a : Nat → Nat) (r i : Nat) :
    d (fun j => 3*a j) r i = 3*d a r i := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih => rw [d,d,ih,ih,absDiff,absDiff]; omega


def sparse (a : Nat → Nat) (h L K r : Nat) :=
  if h ≤ r+L ∧ holes a L r ≤ K then 1 else 0

/-- A count on the L rows just before a positive tip. -/
theorem count (a : Nat → Nat) (h L K D H : Nat) (dp : 0 < D)
    (pos : ∀ j, 0 < a j) (hot : 0 < d a h 0) (raw : ∀ j, j ≤ h → a j ≤ H) :
    total (sparse a h L K) h ≤ L/D + 1 + (EastScarcity.span D K+1)*(3*H+1) := by
  classical
  let w := sparse a h L K
  let mate := fun r => ∃ k, r < k ∧ k ≤ r+D ∧ holes a L k ≤ K
  let pairCost := fun r => if mate r then w r else 0
  let single := fun r => if mate r then 0 else w r
  have cut (r : Nat) (p : 0 < w r) : h ≤ r+L ∧ holes a L r ≤ K := by
    unfold w sparse at p
    split at p <;> first | assumption | omega
  have unit (r : Nat) : w r ≤ 1 := by unfold w sparse; split <;> omega
  have solo : total single h ≤ L/D + 1 := by
    conv => rhs; rw [← one (L/D+1)]
    apply Persistence.cover 0 _ 0 _ _ single (fun r j => (h-r)/D=j)
    · intro r _ _
      have := unit r
      unfold single; split <;> omega
    · intro r _ u p
      have l : h ≤ r+L := (cut r (by unfold single at p; split at p <;> omega)).1
      have := Nat.div_le_div_right (c:=D) (by omega : h-r ≤ L)
      exact ⟨(h-r)/D,Nat.zero_le _,by omega,rfl⟩
    · intro j _ _ r k _ l u p q er ek
      have div := Nat.div_mul_le_self (h-k) D
      have eq := Nat.div_add_mod (h-r) D
      rw [ek] at div
      rw [Nat.mul_comm D,er] at eq
      have m := Nat.mod_lt (h-r) dp
      have low := (cut k (by unfold single at q; split at q <;> omega)).2
      by_cases e : r=k
      · omega
      have g : mate r := ⟨k,by omega,by omega,low⟩
      unfold single at p
      rw [ite_eq_left g] at p
      omega
  let W := EastScarcity.span D K+1
  let v := fun j => 3*a j
  let z := fun _ : Nat => 0
  have clear (r e : Nat) (_ : r<h) (le : e ≤ 0+h) (band : Surviving v W r e)
      (_ : z (0+h) + z (d v h 0) ≤ z e+0) : pairCost r = 0 := by
    obtain ⟨i,s,g,len,l,_,lev⟩ := band
    unfold pairCost
    split
    · next p =>
      obtain ⟨k,lo,hi,price⟩ := p
      have cap : Level a i s r := by
        intro x xl xu
        have c := lev x xl xu
        unfold v at c
        rw [triple,triple] at c
        omega
      by_cases w' : 0 < w r
      · obtain ⟨low,rp⟩ := cut r w'
        unfold W EastScarcity.span at len
        have c := pair (L:=L) (by omega) lo (by omega) cap
        have := Nat.mul_le_mul (by omega : k-r+1 ≤ D+1) rp
        omega
      omega
    rfl
  have pay : Toll v z z (h+1) := by
    intro i s r y _ _ _ _ _ _ _
    exact Nat.le_refl _
  obtain ⟨j,_,u,_,_,cost⟩ := trace (W:=W) (P:=0) (s:=h) (i:=0)
    (by unfold W; omega) (fun _ => Nat.le_refl _)
    (fun j _ => by unfold v; have := pos j; omega) (by omega) pay
    (by unfold v; rw [triple]; omega) pairCost
    (fun r => by unfold pairCost; have := unit r; split <;> omega) clear
  have bound := Nat.mul_le_mul_left W (by unfold v; have := raw j (by omega); omega :
      v j+1 ≤ 3*H+1)
  have eq : total w h = total single h + total pairCost h := by
    unfold total
    rw [← sumRange_add]
    have funEq : (fun r => single r + pairCost r) = w := by
      funext r; unfold single pairCost; split <;> simp
    rw [funEq]
  change total w h ≤ L/D + 1 + W*(3*H+1)
  unfold total at *
  omega

end Conjecture.LeftZeros
