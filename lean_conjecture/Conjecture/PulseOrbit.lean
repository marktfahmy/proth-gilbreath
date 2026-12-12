import Conjecture.Extremal
import Conjecture.Obstructions

namespace Conjecture.HybridErasure

/-- A finite row with values in {0,2} returns to itself at a dyadic
time no smaller than its support. Later rows inherit the period. -/
private theorem finite_row_period (a : Nat → Nat) (R K m : Nat)
    (vals : ∀ i, d a R i=0 ∨ d a R i=2)
    (zero : ∀ i, K≤i → d a R i=0) (large : K≤2^m) :
    (∀ s i, R≤s → d a s i=0 ∨ d a s i=2) ∧
      ∀ s i, R≤s → d a (s+2^m) i=d a s i := by
  let b := fun i => d a R i/2
  have scale (j : Nat) : d a R j=2*b j := by
    have h := vals j
    dsimp [b]
    omega
  have binary (s i : Nat) : d b s i≤1 := by
    apply binary_cone b s i
    intro j _ _
    have h := vals j
    dsimp [b]; omega
  have scaled (t i : Nat) : d a (R+t) i=2*d b t i := by
    rw [d_restart]
    exact scaled_cone (d a R) b t i 2 (fun j _ _ => scale j)
  have ret (i : Nat) : d a (R+2^m) i=d a R i := by
    rw [scaled,scale]
    have jump := frobenius_jump b m 0 i
    simp only [Nat.zero_add,d] at jump
    have z : b (i+2^m)=0 := by
      dsimp [b]
      rw [zero _ (by omega)]
    rw [z] at jump
    have x := binary (2^m) i
    have y := binary 0 i
    change b i≤1 at y
    omega
  refine ⟨?_,?_⟩
  · intro s i hs
    rw [show s=R+(s-R) by omega,scaled]
    have h := binary (s-R) i
    omega
  · intro s i hs
    have roweq : d a (R+2^m)=d a R := funext ret
    have e1 : s+2^m=(R+2^m)+(s-R) := by omega
    have e2 : s=R+(s-R) := by omega
    rw [e1,d_restart,roweq,←d_restart,←e2]

/-- A finite-supported {0,2} row with a subsequent nonzero half-root
gives an eventually power-of-two-periodic full lifted left edge.
Both 1 and 3 occur arbitrarily late. -/
theorem finite_even_orbit (a : Nat → Nat) (R K : Nat)
    (vals : ∀ i, d a R i=0 ∨ d a R i=2)
    (zero : ∀ i, K≤i → d a R i=0)
    (pulse : ∃ u, R≤u ∧ d a u 0=2) :
    ∃ S m, R≤S ∧
      (∀ s, S≤s → d (Obstruction.liftGap a) (s+1) 0=1 ∨
        d (Obstruction.liftGap a) (s+1) 0=3) ∧
      (∀ s, S≤s → d (Obstruction.liftGap a) (s+2^m+1) 0=
        d (Obstruction.liftGap a) (s+1) 0) ∧
      (∀ N, ∃ s, N≤s ∧ d (Obstruction.liftGap a) (s+1) 0=1) ∧
      (∀ N, ∃ s, N≤s ∧ d (Obstruction.liftGap a) (s+1) 0=3) := by
  let m := K
  let P := 2^m
  have positive : 0<P := Nat.pow_pos (by decide)
  have large : K≤2^m := Nat.le_of_lt Nat.lt_two_pow_self
  obtain ⟨ends,period⟩ := finite_row_period a R K m vals zero large
  have pulses (N : Nat) : ∃ u, N≤u ∧ R≤u ∧ d a u 0=2 := by
    obtain ⟨u,hu,eq⟩ := pulse
    have again (k : Nat) : d a (u+k*P) 0=2 := by
      induction k with
      | zero => simpa using eq
      | succ k ih =>
        rw [Nat.succ_mul,←Nat.add_assoc,period _ _ (by omega),ih]
    have big := Nat.le_mul_of_pos_right N positive
    exact ⟨u+N*P,by omega,by omega,again N⟩
  let f := fun t => d (Obstruction.liftGap a) (t+1) 0
  have fodd (t : Nat) : f t%2=1 := by
    induction t with
    | zero => rfl
    | succ t ih =>
      change d (Obstruction.liftGap a) (t+2) 0%2=1
      rw [Obstruction.liftGap_left_step,absDiff_bit]
      change (f t%2+(2*d a t 0)%2)%2=1
      omega
  have step (t : Nat) : f (t+1)=absDiff (f t) (2*d a t 0) := Obstruction.liftGap_left_step a t
  have small : ∃ T, R≤T ∧ f T≤3 := by
    apply Classical.byContradiction
    intro never
    have big (t : Nat) (ht : R≤t) : 3<f t := by
      apply Classical.byContradiction
      intro low
      exact never ⟨t,ht,by omega⟩
    have drain (t : Nat) (ht : R≤t) : f (t+1)+2*d a t 0=f t := by
      have x := big t ht
      have y := ends t 0 ht
      rw [step]
      unfold absDiff
      omega
    obtain ⟨v,⟨T,hT,val⟩,minimal⟩ := least_nat_witness
      (P := fun x => ∃ t, R≤t ∧ f t=x) ⟨f R,R,by omega,rfl⟩
    have stay (k : Nat) : f (T+k)=v := by
      induction k with
      | zero => simpa using val
      | succ k ih =>
        have q := drain (T+k) (by omega)
        have lb := minimal _ ⟨T+k+1,by omega,rfl⟩
        rw [←Nat.add_assoc]
        omega
    obtain ⟨U,hU,_,u⟩ := pulses T
    have old := stay (U-T)
    rw [show T+(U-T)=U by omega] at old
    have new := stay (U-T+1)
    rw [show T+(U-T+1)=U+1 by omega] at new
    have q := drain U (by omega)
    omega
  obtain ⟨T,hT,first⟩ := small
  have stable (k : Nat) : f (T+k)=1 ∨ f (T+k)=3 := by
    induction k with
    | zero =>
      have odd := fodd T
      simp only [Nat.add_zero]
      omega
    | succ k ih =>
      rw [←Nat.add_assoc,step]
      have h := ends (T+k) 0 (by omega)
      unfold absDiff
      omega
  have range (s : Nat) (hs : T≤s) : f s=1 ∨ f s=3 := by
    simpa only [show T+(s-T)=s by omega] using stable (s-T)
  have toggle (s : Nat) (hs : T≤s) :
      f (s+1) = if d a s 0=2 then 4-f s else f s := by
    rw [step]
    have h := range s hs
    have h2 := ends s 0 (by omega)
    unfold absDiff
    split <;> omega
  have adj (s : Nat) (hs : T≤s) :
      (f (s+1)=f (s+P+1)) ↔ f s=f (s+P) := by
    rw [toggle s hs,toggle (s+P) (by omega),period s 0 (by omega)]
    have a1 := range s hs
    have a2 := range (s+P) (by omega)
    split <;> omega
  have same (s k : Nat) (hs : T≤s) :
      (f (s+k)=f (s+k+P)) ↔ f s=f (s+P) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show s+(k+1)+P=s+k+P+1 by omega,show s+(k+1)=s+k+1 by omega]
      exact (adj (s+k) (by omega)).trans ih
  refine ⟨T,m+1,hT,range,?_,?_,?_⟩
  · intro s hs
    change f (s+2^(m+1))=f s
    have rel := same s P hs
    have a1 := range s hs
    have a2 := range (s+P) (by omega)
    have a3 := range (s+P+P) (by omega)
    rw [Nat.pow_succ]
    change f (s+P*2)=f s
    rw [show s+P*2=s+P+P by omega]
    rcases a1 with a1|a1 <;> rcases a2 with a2|a2 <;> rcases a3 with a3|a3 <;> omega
  · intro N
    obtain ⟨u,hu,_,h⟩ := pulses (max T N)
    have a1 := range u (by omega)
    have a2 := toggle u (by omega)
    rw [ite_eq_left h] at a2
    rcases a1 with one|three
    · exact ⟨u,by omega,one⟩
    · exact ⟨u+1,by omega,by change f (u+1)=_; omega⟩
  · intro N
    obtain ⟨u,hu,_,h⟩ := pulses (max T N)
    have a1 := range u (by omega)
    have a2 := toggle u (by omega)
    rw [ite_eq_left h] at a2
    rcases a1 with one|three
    · exact ⟨u+1,by omega,by change f (u+1)=_; omega⟩
    · exact ⟨u,by omega,three⟩

end Conjecture.HybridErasure
