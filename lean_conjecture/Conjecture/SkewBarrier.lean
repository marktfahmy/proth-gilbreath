import Conjecture.LagDensity
import Conjecture.SingleAncestor

namespace Conjecture.SkewBarrier
open GreedyFootprint LagDensity

/-- A binary word whose first difference is a translate by D. -/
def wave (D n : Nat) : Nat :=
  if 2 ≤ D ∧ D ≤ n then absDiff (wave D (n-D)) (wave D (n-D+1)) else 1
termination_by n
decreasing_by all_goals omega

private theorem bit (D n : Nat) : wave D n ≤ 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [wave]
    split
    · have := ih (n-D) (by omega)
      have := ih (n-D+1) (by omega)
      unfold absDiff
      omega
    omega

private theorem init (D n : Nat) (l : n < D) : wave D n = 1 := by
  rw [wave,ite_eq_right (by omega)]

private theorem rule {D : Nat} (d2 : 2 ≤ D) (n : Nat) :
    wave D (n+D) = absDiff (wave D n) (wave D (n+1)) := by
  rw [wave,ite_eq_left (by omega), Nat.add_sub_cancel]

private theorem shift {D : Nat} (d2 : 2 ≤ D) (n i : Nat) :
    d (wave D) n i = wave D (i+n*D) := by
  induction n generalizing i with
  | zero => simp [d]
  | succ n ih =>
    rw [d,ih,ih,Nat.succ_mul, ← Nat.add_assoc,rule d2,
      show i+1+n*D=i+n*D+1 by omega]

private def cycle (D : Nat) := D*D-1

private theorem period {D : Nat} (d2 : 2 ≤ D) (dyad : ∃ b, D=2^b) (n : Nat) :
    wave D (n+cycle D) = wave D n := by
  have inc := Nat.mul_le_mul_right D d2
  have after (i : Nat) : wave D (i+1+cycle D) = wave D (i+1) := by
    obtain ⟨b,db⟩ := dyad
    have jump := frobenius_jump (wave D) b 0 i
    rw [← db,Nat.zero_add,shift d2,d,d,rule d2] at jump
    rw [show i+1+cycle D=i+D*D by unfold cycle; omega]
    have := bit D i
    have := bit D (i+1)
    have := bit D (i+D*D)
    unfold absDiff at jump
    omega
  cases n with
  | succ i => exact after i
  | zero =>
    rw [Nat.zero_add]
    have h := rule d2 (cycle D)
    have z := rule d2 0
    rw [show cycle D+D=D-1+1+cycle D by omega,after,show D-1+1=D by omega,
      Nat.add_comm (cycle D) 1,after 0] at h
    rw [Nat.zero_add] at z
    have := bit D (cycle D)
    have := bit D 1
    have := bit D 0
    unfold absDiff at h z
    omega

private theorem reduce {D : Nat} (d2 : 2 ≤ D) (dyad : ∃ b, D=2^b) (n : Nat) :
    wave D n = wave D (n % cycle D) := by
  have p : 0 < cycle D := by unfold cycle; have := Nat.mul_le_mul_right D d2; omega
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases l : n < cycle D
    · rw [Nat.mod_eq_of_lt l]
    have h := ih (n-cycle D) (by omega)
    rw [← Nat.sub_add_cancel (Nat.le_of_not_gt l),period d2 dyad,Nat.add_mod_right]
    exact h

private def phase (D t i : Nat) := (cycle D + 1 - D)*(t+1) + (cycle D - D)*i

/-- These are ordinary gaps. They have the same parity pattern as the
prime gaps, and their sizes are bounded independently of D. -/
def gaps (D : Nat) : Nat → Nat
  | 0 => 1
  | i+1 => 4 + 6 * wave D (phase D 0 i)

private theorem steps {D : Nat} (d2 : 2 ≤ D) (t i : Nat) :
    phase D (t+1) i = phase D t (i+1) + 1 ∧
    phase D t (i+1) + D = phase D t i + cycle D := by
  have hi : D ≤ cycle D := by
    unfold cycle
    have bigger : D*D ≤ D*D*D := Nat.le_mul_of_pos_right _ (by omega)
    have := Nat.mul_le_mul_right D d2
    omega
  unfold phase
  rw [Nat.mul_succ,Nat.mul_succ (cycle D - D) i]
  omega

private theorem region {D : Nat} (d2 : 2 ≤ D) (dyad : ∃ b, D=2^b) (t i : Nat) :
    d (gaps D) t (i+1) = (if t=0 then 4 else 0) + 6*wave D (phase D t i) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [d,ih,ih,(steps d2 t i).1]
    have h := rule d2 (phase D t (i+1))
    rw [(steps d2 t i).2, period d2 dyad] at h
    have := bit D (phase D t (i+1))
    have := bit D (phase D t (i+1)+1)
    unfold absDiff at *
    split <;> simp <;> omega

private theorem back {x y P : Nat} (l : 1 ≤ P)
    (eq : x%P = (y+1)%P) : (x+(P-1))%P = y%P := by
  rw [← Nat.mod_add_mod,eq,Nat.mod_add_mod,show y+1+(P-1)=y+P by omega,Nat.add_mod_right]

private theorem inner {D : Nat} (d2 : 2 ≤ D) (dyad : ∃ b, D=2^b) (t i : Nat)
    (hot : wave D (phase D t i) = 1)
    (k : Nat) (bound : k ≤ cycle D+D-1)
    (eq : k%cycle D = phase D t i%cycle D) :
    D*(i+1+t) + k ≤ D * leaf (gaps D) t (i+1) + (t+cycle D+D-1) := by
  have hP : D ≤ cycle D := by
    unfold cycle
    have bigger : D*D ≤ D*D*D := Nat.le_mul_of_pos_right _ (by omega)
    have := Nat.mul_le_mul_right D d2
    omega
  induction t generalizing i k with
  | zero => rw [leaf,Nat.add_zero]; omega
  | succ t ih =>
    obtain ⟨e,r⟩ := steps d2 t i
    have link := rule d2 (phase D t (i+1))
    rw [r,period d2 dyad, ← e,hot] at link
    have bit1 := bit D (phase D t (i+1))
    have bit0 := bit D (phase D t i)
    unfold absDiff at link
    rw [leaf]
    have back1 : (k+(cycle D-1))%cycle D = phase D t (i+1)%cycle D := back (by omega) (by rwa [← e])
    split <;> rename_i cond <;> rw [region d2 dyad,region d2 dyad] at cond
    · have w0 : wave D (phase D t i) = 1 := by omega
      have w1 : wave D (phase D t (i+1)) = 0 := by omega
      have low : k ≤ cycle D := by
        apply Nat.le_of_not_gt
        intro bad
        have eq1 : (k-1)%cycle D = phase D t (i+1)%cycle D := by
          rw [show k+(cycle D-1)=k-1+cycle D by omega,Nat.add_mod_right] at back1
          exact back1
        have u : wave D (k-1) = 0 := by
          rwa [reduce d2 dyad (k-1),eq1,← reduce d2 dyad]
        rw [show k-1=(k-1-cycle D)+cycle D by omega, period d2 dyad,
          init _ _ (by omega)] at u
        omega
      have eq0 : (k+(D-1))%cycle D = phase D t i%cycle D := by
        rw [← Nat.mod_add_mod,eq,Nat.mod_add_mod,e,show phase D t (i+1)+1+(D-1)=
          phase D t (i+1)+D by omega,r,Nat.add_mod_right]
      have c := ih i w0 (k+(D-1)) (by omega) eq0
      rw [← Nat.add_assoc,Nat.mul_succ]
      omega
    · have w1 : wave D (phase D t (i+1)) = 1 := by omega
      obtain ⟨k',b,ek,c⟩ : ∃ k', k' ≤ cycle D+D-1 ∧
          k'%cycle D = phase D t (i+1)%cycle D ∧ k ≤ k'+1 := by
        by_cases z : k=0
        · exact ⟨k+(cycle D-1),by omega,back1,by omega⟩
        rw [show k+(cycle D-1)=k-1+cycle D by omega,Nat.add_mod_right] at back1
        exact ⟨k-1,by omega,back1,by omega⟩
      have h := ih (i+1) w1 k' b ek
      rw [show i+1+(t+1)=i+1+1+t by omega]
      omega


private theorem first {D : Nat} (d2 : 2 ≤ D) : wave D (phase D 0 0) = 0 := by
  have zero (n i : Nat) (l : n+i+1 < D) : d (wave D) (n+1) i = 0 := by
    induction n generalizing i with
    | zero =>
      rw [d,d,d, init _ _ (by omega),init _ _ (by omega)]
      rfl
    | succ n ih =>
      rw [d,ih _ (by omega),ih _ (by omega)]
      rfl
  have h := zero (D-2) 0 (by omega)
  rw [shift d2,Nat.zero_add, show D-2+1=D-1 by omega] at h
  have hi := Nat.mul_le_mul_right D d2
  rw [show phase D 0 0=(D-1)*D by
    unfold phase cycle
    rw [Nat.mul_zero,Nat.add_zero,Nat.mul_one,Nat.sub_mul,Nat.one_mul]
    omega]
  exact h

theorem nonunit {D : Nat} (d2 : 2 ≤ D) (dyad : ∃ b, D=2^b)
    (s : Nat) (pos : 0 < s) : d (gaps D) s 0 = 3 := by
  induction s with
  | zero => omega
  | succ s ih =>
    rw [d,region d2 dyad]
    cases s with
    | zero => rw [first d2]; rfl
    | succ t =>
      rw [ih (by omega),ite_eq_right (by omega)]
      have := bit D (phase D (t+1) 0)
      unfold absDiff
      omega

private theorem hit {D : Nat} (d2 : 2 ≤ D) (dyad : ∃ b, D=2^b)
    (t : Nat) (fit : D+1 ∣ t+1) : wave D (phase D t 0) = 1 := by
  have hi := Nat.mul_le_mul_right D d2
  have alg : (cycle D+1-D)*(D+1)=cycle D*D := by
    unfold cycle
    have bigger : D*D ≤ D*D*D := Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.sub_add_cancel (by omega),Nat.mul_succ,Nat.sub_mul,Nat.sub_mul,Nat.one_mul]
    omega
  obtain ⟨j,hj⟩ := fit
  unfold phase
  rw [Nat.mul_zero,Nat.add_zero,hj,← Nat.mul_assoc,alg,Nat.mul_assoc,
    reduce d2 dyad,Nat.mul_mod_right,init D 0 (by omega)]


/-- The square-root scale cannot be increased by a power in a theorem
using just positivity, the prime gap parity pattern and an upper bound
on gap sizes. The sequence is allowed to depend on D. -/
theorem sharp {D : Nat} (d2 : 2 ≤ D) (dyad : ∃ b, D=2^b) :
    gaps D 0 = 1 ∧ (∀ i, gaps D (i+1)=4 ∨ gaps D (i+1)=10) ∧
      ∀ s, 1 ≤ s → s ≤ D*D →
        d (gaps D) s 0 = 3 ∧ lag (gaps D) s ≤ 4*D := by
  refine ⟨rfl,?_,?_⟩
  · intro i
    rw [gaps]
    have := bit D (phase D 0 i)
    omega
  intro s hs u
  refine ⟨nonunit d2 dyad s hs,?_⟩
  unfold lag
  by_cases small : s < D+1
  · omega
  let t := s - s%(D+1) - 1
  have rem := Nat.mod_lt s (by omega : 0 < D+1)
  have fit : t+1 ≤ s := by unfold t; omega
  have jump : D+1 ∣ t+1 := by
    refine ⟨s/(D+1),?_⟩
    have := Nat.div_add_mod s (D+1)
    unfold t
    omega
  have pos : 0 < t := by have := Nat.le_of_dvd (by omega : 0 < t+1) jump; omega
  have hp := hit d2 dyad t jump
  have choose : leaf (gaps D) (t+1) 0 = leaf (gaps D) t 1 := by
    rw [leaf,region d2 dyad,nonunit d2 dyad t pos,hp, ite_eq_right (by omega)]
  have l := SingleAncestor.leaf_zero_mono_depth (gaps D) _ _ fit
  rw [choose] at l
  have limit : D ≤ cycle D := by
    unfold cycle
    have := Nat.mul_le_mul_right D d2
    omega
  have b := Nat.mod_lt (phase D t 0) (by omega : 0 < cycle D)
  have w := inner d2 dyad t 0 hp (phase D t 0%cycle D) (by omega) (Nat.mod_mod _ _)
  rw [show 0+1=1 by omega] at w
  have a1 := Nat.mul_le_mul_left D l
  have a2 := Nat.mul_le_mul_left D (by unfold t; omega : s ≤ 1+t+D)
  rw [Nat.mul_add] at a2
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < D)
  rw [Nat.mul_sub, Nat.mul_left_comm D 4]
  unfold cycle at *
  omega

end Conjecture.SkewBarrier
