import Conjecture.AdaptivePersistence

namespace Conjecture.EastCompression

open RootLyapunov

/-- The entries in a cone row are bounded by its actual tip height.
Extremal rigidity makes every one of them zero or the tip height. -/
def Level (a : Nat → Nat) (i s b : Nat) : Prop :=
  ∀ j, i ≤ j → j+b ≤ i+s → d a b j ≤ d a s i

theorem binary {a : Nat → Nat} {i s b : Nat} (bs : b ≤ s)
    (le : Level a i s b) : Persistence.Survives a b i (s-b) (d a s i) := by
  refine ⟨by rw [show b+(s-b)=s by omega],?_⟩
  exact extremal_seeds (d a b) (s-b) i (d a s i)
    (fun j l h => le j l (by omega)) (by rw [← d_restart,show b+(s-b)=s by omega])

/-- A surviving two-valued interval, indexed by the raw right endpoint. -/
def Surviving (a : Nat → Nat) (W t e : Nat) : Prop :=
  ∃ i s, i+s = e ∧ t+W ≤ s+1 ∧ t ≤ s ∧ 3 ≤ d a s i ∧ Level a i s t

/-- Pay for a change of right endpoint by an increase in height.
Only a single surviving two-valued interval enters the test. -/
def Toll (a C F : Nat → Nat) (N : Nat) : Prop :=
  ∀ i s r y, i+s < N → r < s → 3 ≤ d a s i →
    Level a i s (r+1) → i ≤ y → y+r ≤ i+s → d a s i < d a r y →
    C (i+s) + F (d a s i) ≤ C (y+r) + F (d a r y)

private theorem lift {a : Nat → Nat} {i s b t : Nat}
    (init : Level a i s b) (bt : b ≤ t) : Level a i s t := by
  intro j l u
  have h := cone_cap (d a b) (t-b) j (d a s i)
    (fun x xl xu => init x (by omega) (by omega))
  rwa [← d_restart,show b+(t-b)=t by omega] at h

private theorem charge {a : Nat → Nat} {W i b s : Nat}
    (loss : Nat → Nat) (unit : ∀ t, loss t ≤ 1)
    (bs : b ≤ s) (hot : 3 ≤ d a s i)
    (band : Level a i s b)
    (ok : ∀ t, t < s → Surviving a W t (i+s) → loss t = 0) :
    sumRange loss 0 s ≤ sumRange loss 0 b + (W-1) := by
  have est (k : Nat) (l : b ≤ k) (u : k ≤ s) :
      sumRange loss 0 k ≤ sumRange loss 0 b + (k+W-(s+1)) := by
    induction k with
    | zero => rw [show b=0 by omega]; omega
    | succ k ih =>
      by_cases eq : b=k+1
      · rw [eq]; omega
      rw [sumRange, Nat.zero_add]
      have old := ih (by omega) (by omega)
      by_cases fit : k+W ≤ s+1
      · rw [ok k u ⟨i,s,rfl,fit,by omega,hot,lift band (by omega)⟩]
        omega
      have := unit k
      omega
  have := est s bs (Nat.le_refl _)
  omega

/-- Project a tip onto one raw entry. The same entry bounds the displacement
and the number of tested rows lacking a surviving band nearby. -/
theorem trace {a C F : Nat → Nat} {N W i s P : Nat} (wp : 0 < W) (bound : ∀ u, F u ≤ P)
    (pos : ∀ j, j < N → 0 < a j) (fit : i+s < N)
    (pay : Toll a C F N)
    (hot : 3 ≤ d a s i) (loss : Nat → Nat) (unit : ∀ t, loss t ≤ 1)
    (clear : ∀ t e, t < s → e ≤ i+s → Surviving a W t e →
      C (i+s)+F (d a s i) ≤ C e+P → loss t = 0) :
    ∃ j, i ≤ j ∧ j ≤ i+s ∧ d a s i ≤ a j ∧
      C (i+s) + F (d a s i) ≤ C j + F (a j) ∧
      sumRange loss 0 s + W * d a s i ≤ W * (a j+1) := by
  induction s using Nat.strongRecOn generalizing i with
  | ind s ih =>
    have zero (t : Nat) (ts : t < s) (wide : Surviving a W t (i+s)) : loss t = 0 :=
      clear t (i+s) ts (by omega) wide (Nat.add_le_add_left (bound _) _)
    have top : Level a i s s := by
      intro j l u
      rw [show j=i by omega]
      exact Nat.le_refl _
    obtain ⟨b,init,first⟩ := least_nat_witness (P := Level a i s) ⟨s,top⟩
    have bs := first s top
    have cost := charge (W := W) loss unit bs hot init zero
    cases b with
    | zero =>
      have eq : a (i+s) = d a s i := by
        have h := (binary bs init).2 (i+s) (by omega) (by omega)
        rw [d] at h
        exact h.resolve_left (Nat.ne_of_gt (pos (i+s) fit))
      refine ⟨i+s,by omega,by omega,by omega,by rw [eq]; exact Nat.le_refl _,?_⟩
      rw [eq, Nat.mul_succ]
      rw [sumRange] at cost
      omega
    | succ b =>
      have rise : ∃ y, i ≤ y ∧ y+b ≤ i+s ∧ d a s i < d a b y := by
        apply Classical.byContradiction
        intro no
        have bad := first b (fun j l u => Nat.le_of_not_gt fun h => no ⟨j,l,u,h⟩)
        omega
      obtain ⟨y,yl,yu,rise⟩ := rise
      have move := pay i s b y fit bs hot init yl yu rise
      have sub : ∀ t e, t < b → e ≤ y+b → Surviving a W t e →
          C (y+b)+F (d a b y) ≤ C e+P → loss t = 0 := by
        intro t e u v w f
        exact clear t e (by omega) (by omega) w (by omega)
      obtain ⟨j,jl,ju,big,dist,lost⟩ := ih b bs (i := y) (by omega) (by omega)
        sub
      refine ⟨j,by omega,by omega,by omega,by omega,?_⟩
      have limit := Nat.mul_le_mul_left W rise
      rw [Nat.mul_succ] at limit
      rw [sumRange,Nat.zero_add] at cost
      have := unit b
      omega

end Conjecture.EastCompression
