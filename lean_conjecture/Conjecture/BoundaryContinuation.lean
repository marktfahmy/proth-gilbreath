import Conjecture.Pascal
import Conjecture.Edge

namespace Conjecture.BoundaryContinuation

/-- An observed temporal boundary and an attained spatial endpoint. -/
def Attains (b : Nat → Nat) (n x : Nat) : Prop :=
  ∃ a : Nat → Nat, (∀ t, t ≤ n → d a t 0 = b t) ∧ a n = x

/-- The inverse triangle which selects the larger branch at every site. -/
def P (b : Nat → Nat) : Nat → Nat → Nat
  | 0,t => b t
  | j+1,t => P b j t + P b j (t+1)

def pulse (k t : Nat) := if t=k then 1 else 0

private theorem pulse_eval (n k t : Nat) :
    P (pulse k) n t = if t ≤ k then binomial n (k-t) else 0 := by
  induction n generalizing t with
  | zero =>
    unfold P pulse
    by_cases h : t ≤ k
    · rw [ite_eq_left h]
      cases eq : k-t with
      | zero => simp [binomial,show t=k by omega]
      | succ a => simp [binomial,show t≠k by omega]
    · simp [h,show t≠k by omega]
  | succ n ih =>
    rw [P,ih,ih]
    by_cases h : t < k
    · rw [ite_eq_left (by omega),ite_eq_left (by omega),ite_eq_left (by omega),
        show k-t=(k-(t+1))+1 by omega,binomial,Nat.add_comm]
    · by_cases eq : t=k
      · subst k
        simp [binomial,show ¬t+1≤t by omega]
        cases n <;> rfl
      · simp [show ¬t≤k by omega,show ¬t+1≤k by omega]

/-- Every legal inverse move chooses addition or, when possible, subtraction. -/
def fork (f : Bool) (x y : Nat) := if f && decide (y≤x) then x-y else x+y

def inverse (b : Nat → Nat) (f : Nat → Nat → Bool) : Nat → Nat → Nat
  | 0,t => b t
  | j+1,t => fork (f j t) (inverse b f j t) (inverse b f j (t+1))

private theorem forward_inverse (b f) (s j : Nat) :
    d (fun i => inverse b f i 0) s j = inverse b f j s := by
  induction s generalizing j with
  | zero => rfl
  | succ s ih =>
    rw [d,ih,ih,inverse]
    unfold fork absDiff
    split <;> rename_i hb
    · have := (Bool.and_eq_true_iff.mp hb).2
      have := of_decide_eq_true this
      omega
    · omega

theorem inverse_endpoint_iff (b : Nat → Nat) (n x : Nat) :
    Attains b n x ↔ ∃ f, inverse b f n 0 = x := by
  constructor
  · rintro ⟨a,edge,rfl⟩
    let f := fun j t => decide (d a t (j+1)<d a t j)
    have hit (j t : Nat) (width : j+t≤n) : inverse b f j t=d a t j := by
      induction j generalizing t with
      | zero => exact (edge t (by omega)).symm
      | succ j ih =>
        rw [inverse,ih t (by omega),ih (t+1) (by omega),d]
        unfold fork f absDiff
        split <;> rename_i hb
        · have := (Bool.and_eq_true_iff.mp hb).1
          have := of_decide_eq_true this
          omega
        · by_cases h : d a t (j+1)<d a t j
          · have le : d a t j-d a t (j+1)+(d a t (j+1)-d a t j)≤d a t j := by omega
            simp [h,le] at hb
          · omega
    exact ⟨f,hit n 0 (by omega)⟩
  · rintro ⟨f,he⟩
    exact ⟨_,fun t _ => forward_inverse b f t 0,he⟩

/-- Downward spatial changes pay the exact nonnegative loss of the endpoint,
after their contributions are added by Pascal transport. -/
def loss (u : Nat → Nat → Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | j+1,t => loss u j t + loss u j (t+1) + (u j t - u (j+1) t)

theorem inverse_loss_identity (b f) (j t : Nat) :
    inverse b f j t + 2 * loss (inverse b f) j t = P b j t := by
  induction j generalizing t with
  | zero => simp [inverse,loss,P]
  | succ j ih =>
    rw [P,←ih t,←ih (t+1),loss,inverse]
    unfold fork
    split <;> rename_i hb
    · have := (Bool.and_eq_true_iff.mp hb).2
      have := of_decide_eq_true this
      omega
    · omega

/-- Feasible positive subtraction in the maximal cone, with both coordinates explicit. -/
def Legal (b : Nat → Nat) (n j t : Nat) : Prop :=
  j+t < n ∧ 0 < P b j (t+1) ∧ P b j (t+1) ≤ P b j t

def weight (b : Nat → Nat) (n j t : Nat) :=
  binomial (n-(j+1)) t * P b j (t+1)

private theorem transport_lower (u : Nat → Nat → Nat) (k j v : Nat) (mass : Nat)
    (atSite : mass ≤ loss u j v) (t : Nat) :
    P (pulse v) k t * mass ≤ loss u (j+k) t := by
  induction k generalizing t with
  | zero =>
    simp only [P,Nat.add_zero,pulse]
    split <;> rename_i h
    · simpa [h] using atSite
    · simp
  | succ k ih =>
    rw [P,Nat.add_mul,show j+(k+1)=j+k+1 by omega,loss]
    have := ih t
    have := ih (t+1)
    omega

private theorem switch_attained (b : Nat → Nat) (n j t : Nat) (legal : Legal b n j t) :
    ∃ x, Attains b n x ∧ x+2*weight b n j t=P b n 0 := by
  rcases legal with ⟨width,pos,le⟩
  let f := fun (k s : Nat) => decide (k=j ∧ s=t)
  let u := inverse b f
  have before (k s : Nat) (hk : k≤j) : u k s=P b k s ∧ loss u k s=0 := by
    induction k generalizing s with
    | zero => exact ⟨rfl,rfl⟩
    | succ k ih =>
      have l := ih s (by omega)
      have r := ih (s+1) (by omega)
      have eq : u (k+1) s=u k s+u k (s+1) := by
        simp [u,inverse,f,fork,show k≠j by omega]
      rw [P,loss,eq,l.1,r.1,l.2,r.2]
      omega
  have first (s : Nat) : loss u (j+1) s=pulse t s * P b j (t+1) := by
    have l := before j s (by omega)
    have r := before j (s+1) (by omega)
    rw [loss,l.2,r.2]
    change 0+0+(u j s-fork (f j s) (u j s) (u j (s+1)))=_
    rw [l.1,r.1]
    by_cases e : s=t
    · subst s
      simp [f,fork,le,pulse]
      omega
    · simp [f,fork,pulse,e]
  have later (k s : Nat) : loss u (j+1+k) s = P (pulse t) k s * P b j (t+1) := by
    induction k generalizing s with
    | zero => exact first s
    | succ k ih =>
      rw [Nat.add_succ,loss,ih,ih,P,Nat.add_mul]
      have eq : u (j+1+k+1) s = u (j+1+k) s + u (j+1+k) (s+1) := by
        simp [u,inverse,f,fork,show j+1+k≠j by omega]
      rw [eq]
      omega
  have exactL := later (n-(j+1)) 0
  rw [show j+1+(n-(j+1))=n by omega,pulse_eval] at exactL
  simp only [Nat.zero_le,ite_eq_left,Nat.sub_zero] at exactL
  exact ⟨u n 0,(inverse_endpoint_iff ..).mpr ⟨f,rfl⟩,by
    simpa only [u,weight,←exactL] using inverse_loss_identity b f n 0⟩

private theorem first_loss (b : Nat → Nat) (n : Nat) (f : Nat → Nat → Bool) :
    inverse b f n 0=P b n 0 ∨ ∃ j t, Legal b n j t ∧ weight b n j t≤loss (inverse b f) n 0 := by
  let u := inverse b f
  let Found := ∃ j t, Legal b n j t ∧ weight b n j t ≤ loss u n 0
  have scan (j : Nat) (hj : j ≤ n) : (∀ t, j+t≤n → u j t=P b j t) ∨ Found := by
    induction j with
    | zero => exact Or.inl (fun _ _ => rfl)
    | succ j ih =>
      rcases ih (by omega) with ok|found
      · by_cases has : ∃ t, j+t<n ∧ u (j+1) t ≠ u j t + u j (t+1)
        · obtain ⟨t,ht,switch⟩ := has
          have l := ok t (by omega)
          have r := ok (t+1) (by omega)
          change fork (f j t) (u j t) (u j (t+1)) ≠ _ at switch
          unfold fork at switch
          split at switch <;> rename_i he
          · have side := of_decide_eq_true (Bool.and_eq_true_iff.mp he).2
            have delta : u (j+1) t = u j t - u j (t+1) := by
              change fork (f j t) (u j t) (u j (t+1)) = _
              unfold fork
              rw [ite_eq_left he]
            have atSite : P b j (t+1) ≤ loss u (j+1) t := by
              rw [loss,delta]
              omega
            have moved := transport_lower u (n-(j+1)) (j+1) t _ atSite 0
            rw [pulse_eval,show j+1+(n-(j+1))=n by omega] at moved
            exact Or.inr ⟨j,t,⟨ht,by omega,by omega⟩,by simpa [weight] using moved⟩
          · exact False.elim (switch rfl)
        · refine Or.inl (fun t ht => ?_)
          have eq := Classical.byContradiction (p:=u (j+1) t = u j t + u j (t+1))
            (fun bad => has ⟨t,by omega,bad⟩)
          rw [eq,ok t (by omega),ok (t+1) (by omega),P]
      · exact Or.inr found
  rcases scan n (Nat.le_refl _) with ok|found
  · exact Or.inl (ok 0 (by omega))
  · exact Or.inr found

/-- The largest possible endpoint and all one-switch deficits are attained.
Every smaller endpoint loses at least as much as one eligible switch. Thus
the least displayed cost gives the exact second-largest attainable endpoint. -/
theorem inverse_top_spectrum (b : Nat → Nat) (n : Nat) :
    Attains b n (P b n 0) ∧
    (∀ j t, Legal b n j t → ∃ x, Attains b n x ∧ x+2*weight b n j t=P b n 0) ∧
    (∀ x, Attains b n x → x=P b n 0 ∨ ∃ j t, Legal b n j t ∧ x+2*weight b n j t≤P b n 0) := by
  have ceiling (j t : Nat) : inverse b (fun _ _ => false) j t=P b j t := by
    induction j generalizing t with
    | zero => rfl
    | succ j ih => simp [inverse,P,fork,ih]
  refine ⟨(inverse_endpoint_iff ..).mpr ⟨_,ceiling n 0⟩,switch_attained b n,?_⟩
  intro x hx
  obtain ⟨f,rfl⟩ := (inverse_endpoint_iff ..).mp hx
  rcases first_loss b n f with eq|⟨j,t,legal,le⟩
  · exact Or.inl eq
  · have := inverse_loss_identity b f n 0
    exact Or.inr ⟨j,t,legal,by omega⟩

/-- A forbidden spatial endpoint gives an unconditional finite disproof
criterion. Only parity is used to read the putative prime boundary. -/
theorem not_gilbreath_of_inverse_hole (s n : Nat)
    (hole : ¬ Attains (fun t => bitRow h1 (s+t) 0) n (h s n)) :
    ¬ GilbreathConjecture := by
  intro good
  have bound := gilbreath_iff_boundary.mp good
  apply hole
  refine ⟨fun j => h s j,fun t _ => ?_,rfl⟩
  change d (d h1 s) t 0=bitRow h1 (s+t) 0
  rw [bitRow_exact]
  rw [←d_restart]
  have := bound (s+t)
  change d h1 (s+t) 0≤1 at this
  omega

private theorem choose_zero (n : Nat) : binomial n 0 = 1 := by cases n <;> rfl

private theorem choose_far {n k : Nat} (h : n<k) : binomial n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [binomial]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [binomial,ih (by omega),ih (by omega)]

private theorem choose_diag (n : Nat) : binomial n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [binomial,ih,choose_far (by omega)]

private theorem choose_pos {n k : Nat} (h : k≤n) : 0<binomial n k := by
  induction n generalizing k with
  | zero => rw [show k=0 by omega]; decide
  | succ n ih =>
    cases k with
    | zero => rw [choose_zero]; decide
    | succ k => rw [binomial]; have := ih (k:=k) (by omega); omega

private theorem choose_one (n : Nat) : binomial n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [binomial,choose_zero,ih]; omega

private theorem choose_before (n : Nat) : binomial (n+1) n=n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [binomial,ih,choose_diag]

private theorem choose_interior {n k : Nat} (left : 0<k) (right : k<n) :
    n ≤ binomial n k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    by_cases e : k=n
    · simp [e,choose_before]
    · by_cases one : k=1
      · simp [one,choose_one]
      · cases k with
        | zero => omega
        | succ k =>
          rw [binomial]
          have a := ih (k:=k) (by omega) (by omega)
          have z := choose_pos (n:=n) (k:=k+1) (by omega)
          omega

private theorem interior_price {n k j t : Nat} (left : 2≤k) (right : k+2≤n)
    (inside : j+1+t<n) (positive : 0<P (pulse k) j (t+1))
    (legal : P (pulse k) j (t+1)≤P (pulse k) j t) :
    min k (n-k) ≤ weight (pulse k) n j t := by
  let v := n-(j+1)
  have bounds : t<v ∧ j+v+1=n := by dsimp [v]; omega
  have early : t+1≤k := by
    by_cases z : t+1≤k
    · exact z
    · simp [pulse_eval,z] at positive
  let m := k-(t+1)
  have indices : k-t=m+1 ∧ m+(t+1)=k := by dsimp [m]; omega
  have y : P (pulse k) j (t+1)=binomial j m := by simp [pulse_eval,early,m]
  have x : P (pulse k) j t=binomial j (m+1) := by simp [pulse_eval,show t≤k by omega, indices.1]
  rw [y] at positive legal
  rw [x] at legal
  have lt : m < j := by
    by_cases z : m<j
    · exact z
    · rw [choose_far (by omega : j<m+1)] at legal
      omega
  change min k (n-k) ≤ binomial v t * P (pulse k) j (t+1)
  rw [y]
  have va := choose_pos (n:=v) (k:=t) (by omega)
  have boundA := Nat.le_mul_of_pos_right (binomial v t) positive
  have boundB := Nat.le_mul_of_pos_left (binomial j m) va
  by_cases zm : m=0
  · have := choose_interior (k:=t) (by omega) bounds.1
    omega
  · have := choose_interior (by omega : 0<m) lt
    by_cases zt : t=0
    · omega
    · have := choose_interior (by omega : 0<t) bounds.1
      omega

private theorem low_interior {n k : Nat} (left : 2≤k) (right : k+2≤n)
    (f : Nat → Nat → Bool) (low : loss (inverse (pulse k) f) n 0<min k (n-k)) :
    ∀ j t, j+t<n → inverse (pulse k) f j t=P (pulse k) j t := by
  let b := pulse k
  let u := inverse b f
  intro j
  induction j with
  | zero => intro t _; rfl
  | succ j ih =>
    intro t fit
    have l := ih t (by omega)
    have r := ih (t+1) (by omega)
    change u (j+1) t = P b j t+P b j (t+1)
    by_cases down : u (j+1) t < u j t
    · have le : u j (t+1) ≤ u j t ∧ 0<u j (t+1) ∧ u (j+1) t = u j t-u j (t+1) := by
        change fork (f j t) (u j t) (u j (t+1)) < _ at down
        change _ ∧ _ ∧ fork (f j t) (u j t) (u j (t+1))=_
        unfold fork at down ⊢
        split at down <;> rename_i z
        · rw [ite_eq_left z]
          have := of_decide_eq_true (Bool.and_eq_true_iff.mp z).2
          omega
        · omega
      have price := interior_price left right fit (by simpa only [←r] using le.2.1)
        (by simpa only [←r,←l] using le.1)
      have atSite : u j (t+1) ≤ loss u (j+1) t := by rw [loss,le.2.2]; omega
      have moved := transport_lower u (n-(j+1)) (j+1) t _ atSite 0
      simp only [pulse_eval,Nat.zero_le,ite_eq_left,Nat.sub_zero,show j+1+(n-(j+1))=n by omega] at moved
      change _ < min k (n-k) at low
      change min k (n-k) ≤ binomial (n-(j+1)) t * P (pulse k) j (t+1) at price
      change _ ≤ loss (inverse (pulse k) f) n 0 at moved
      change binomial (n-(j+1)) t * inverse (pulse k) f j (t+1) ≤ _ at moved
      rw [r] at moved
      omega
    · change fork (f j t) (u j t) (u j (t+1)) = _
      change u j t=P b j t at l
      change u j (t+1)=P b j (t+1) at r
      rw [←l,←r]
      change ¬fork (f j t) (u j t) (u j (t+1))<_ at down
      unfold fork at down ⊢
      split at down <;> rename_i z
      · rw [ite_eq_left z]
        have := of_decide_eq_true (Bool.and_eq_true_iff.mp z).2
        omega
      · rw [ite_eq_right z]

private theorem edge_backup (u : Nat → Nat → Nat) {n j : Nat} (hj : j≤n) :
    loss u j (n-j)≤loss u n 0 := by
  have z := transport_lower u (n-j) j (n-j) (loss u j (n-j)) (Nat.le_refl _) 0
  simpa [pulse_eval,choose_diag,show j+(n-j)=n by omega] using z

private theorem pulse_small_loss {n k : Nat} (left : 2≤k) (right : k+2≤n)
    (f : Nat → Nat → Bool) (low : loss (inverse (pulse k) f) n 0<min k (n-k)) :
    loss (inverse (pulse k) f) n 0 ≤ 1 := by
  let u := inverse (pulse k) f
  have inner := low_interior left right f low
  have hEdge (j : Nat) (hj : j≤n) : loss u j (n-j)≤1 := by
    induction j with
    | zero => simp [loss]
    | succ j ih =>
      let t := n-(j+1)
      have width : j+t+1=n ∧ n-j=t+1 := by dsimp [t]; omega
      change loss u (j+1) t≤1
      have prev := ih (by omega)
      rw [width.2] at prev
      have maxL := inner j t (by omega)
      have idL := inverse_loss_identity (pulse k) f j t
      change u j t + 2*loss u j t=P (pulse k) j t at idL
      change u j t=P (pulse k) j t at maxL
      have zero : loss u j t=0 := by omega
      have edgeCap : loss u (j+1) t < min k (n-k) :=
        Nat.lt_of_le_of_lt (edge_backup u hj) low
      have idR := inverse_loss_identity (pulse k) f j (t+1)
      change u j (t+1)+2*loss u j (t+1)=P (pulse k) j (t+1) at idR
      have splitR : P (pulse k) j (t+1) ≤ 1 ∨ min k (n-k)+1 ≤ P (pulse k) j (t+1) := by
        by_cases before : k<t+1
        · left; simp [pulse_eval,show ¬t+1≤k by omega]
        · by_cases same : k=t+1
          · left; simp [pulse_eval,same,choose_zero]
          · have lr : 0<k-(t+1) ∧ k-(t+1)<j := by omega
            have large := choose_interior lr.1 lr.2
            right
            simp only [pulse_eval,ite_eq_left (by omega : t+1≤k)]
            omega
      rw [loss,zero,Nat.zero_add] at edgeCap ⊢
      change _ + (u j t - fork (f j t) (u j t) (u j (t+1))) < _ at edgeCap
      change _ + (u j t - fork (f j t) (u j t) (u j (t+1))) ≤ _
      unfold fork at edgeCap ⊢
      split at edgeCap <;> rename_i z
      · rw [ite_eq_left z]
        have := of_decide_eq_true (Bool.and_eq_true_iff.mp z).2
        omega
      · rw [ite_eq_right z]
        omega
  simpa using hEdge n (by omega)

private theorem unit_and_left_switch {n k : Nat} (left : 2≤k) (right : k+2≤n) :
    (∃ x, Attains (pulse k) n x ∧ x+2=binomial n k) ∧
    (∃ x, Attains (pulse k) n x ∧ x+2*k=binomial n k) := by
  have sites (j : Nat) (lo : 0<j) (hi : j+k≤n) :
      Legal (pulse k) n j (k-1) ∧
      weight (pulse k) n j (k-1)=binomial (n-(j+1)) (k-1) := by
    have eq (v : Nat) : P (pulse k) v ((k-1)+1)=1 := by
      rw [show k-1+1=k by omega]; simp [pulse_eval,choose_zero]
    have here : P (pulse k) j (k-1)=j := by
      simp [pulse_eval,show k-(k-1)=1 by omega,choose_one]
    constructor
    · exact ⟨by omega,by rw [eq]; decide,by rw [eq,here]; omega⟩
    · unfold weight; rw [eq,Nat.mul_one]
  have r := sites (n-k) (by omega) (by omega)
  have s := sites (n-k-1) (by omega) (by omega)
  obtain ⟨u,hu,eu⟩ := switch_attained (pulse k) n (n-k) (k-1) r.1
  obtain ⟨v,hv,ev⟩ := switch_attained (pulse k) n (n-k-1) (k-1) s.1
  rw [r.2,show n-(n-k+1)=k-1 by omega,choose_diag] at eu
  rw [s.2,show n-(n-k-1+1)=k by omega] at ev
  have coef : binomial k (k-1)=k := by
    have := choose_before (k-1)
    simpa only [show k-1+1=k by omega] using this
  rw [coef] at ev
  exact ⟨⟨u,hu,by simpa [pulse_eval] using eu⟩,⟨v,hv,by simpa [pulse_eval] using ev⟩⟩

private theorem right_switch_pair {n k : Nat} (left : 2≤k) (right : k+2≤n) :
    ∃ x, Attains (pulse k) n x ∧ x+2*(n-k)=binomial n k := by
  let l := n-k
  have total : n=l+k ∧ 2≤l := by dsimp [l]; omega
  let f := fun (j t : Nat) => decide ((j=l ∨ j=l+1) ∧ j+1+t=n)
  let u := inverse (pulse k) f
  have noSwitch (j t : Nat) (ns : f j t=false) :
      u (j+1) t=u j t+u j (t+1) := by
    change fork (f j t) (u j t) (u j (t+1))=_
    simp [fork,ns]
  have inside (j t : Nat) (ht : j+t<n ∨ j≤l) : loss u j t=0 := by
    induction j generalizing t with
    | zero => rfl
    | succ j ih =>
      have no : f j t=false := by
        simp only [f,decide_eq_false_iff_not]; omega
      rw [loss,noSwitch j t no,ih t (by omega),ih (t+1) (by omega)]
      omega
  have exactI (j t : Nat) (ht : j+t<n ∨ j≤l) : u j t=P (pulse k) j t := by
    have id := inverse_loss_identity (pulse k) f j t
    change u j t+2*loss u j t=_ at id
    rw [inside j t ht] at id
    omega
  have a : u l (k-1)=l := by
    rw [exactI _ _ (by omega)]
    simp [pulse_eval,show k-(k-1)=1 by omega,choose_one]
  have b : u l (k-1+1)=1 := by
    rw [exactI _ _ (by omega),show k-1+1=k by omega]
    simp [pulse_eval,choose_zero]
  have foldFirst : u (l+1) (k-1)=l-1 := by
    change fork (f l (k-1)) (u l (k-1)) (u l (k-1+1))=_
    rw [a,b]
    simp [f,fork,show l+1+(k-1)=n by omega,show 1≤l by omega]
  have one : loss u (l+1) (k-1)=1 := by
    rw [loss,inside _ _ (by omega),inside _ _ (by omega),a,foldFirst]
    omega
  have big : l-1≤u (l+1) (k-2) := by
    rw [exactI _ _ (by omega)]
    simp only [pulse_eval,ite_eq_left (by omega : k-2≤k),show k-(k-2)=2 by omega]
    have := choose_interior (k:=2) (by decide) (show 2<l+1 by omega)
    omega
  have foldNext : u (l+2) (k-2)=u (l+1) (k-2)-(l-1) := by
    change fork (f (l+1) (k-2)) (u (l+1) (k-2)) (u (l+1) (k-2+1))=_
    rw [show k-2+1=k-1 by omega,foldFirst]
    simp [f,fork,show l+1+1+(k-2)=n by omega,big]
  have two : loss u (l+2) (k-2)=l := by
    rw [loss,inside _ _ (by omega),show k-2+1=k-1 by omega,one,foldNext]
    omega
  have carry (a : Nat) (ha : l+2+a≤n) : loss u (l+2+a) (n-(l+2+a))=l := by
    induction a with
    | zero => simpa only [Nat.add_zero,show n-(l+2)=k-2 by omega] using two
    | succ a ih =>
      let j := l+2+a
      let t := n-(j+1)
      change loss u (j+1) t=l
      rw [loss,inside _ _ (by dsimp [j,t]; omega),noSwitch j t (by simp only [f,decide_eq_false_iff_not]; dsimp [j]; omega)]
      have eq : t+1=n-(l+2+a) := by dsimp [t,j]; omega
      rw [eq]
      change 0+loss u (l+2+a) _+_=l
      rw [ih (by omega)]
      omega
  have last := carry (n-(l+2)) (by omega)
  simp only [show l+2+(n-(l+2))=n by omega,Nat.sub_self] at last
  have id := inverse_loss_identity (pulse k) f n 0
  change u n 0+2*loss u n 0=_ at id
  exact ⟨_,(inverse_endpoint_iff ..).mpr ⟨f,rfl⟩,by simpa [pulse_eval,last,l] using id⟩

/-- A single interior one in the temporal trace leaves an unbounded band of
missing endpoints just below the maximum. If l=min(k,n-k)≥2, the three
greatest distinct attainable endpoint values are C(n,k), C(n,k)-2 and
C(n,k)-2l. All three witnesses have the prescribed trace. -/
theorem single_pulse_top_three (n k : Nat) (left : 2≤k) (right : k+2≤n) :
    Attains (pulse k) n (binomial n k) ∧
    (∃ x, Attains (pulse k) n x ∧ x+2=binomial n k) ∧
    (∃ x, Attains (pulse k) n x ∧ x+2*min k (n-k)=binomial n k) ∧
    (∀ x, Attains (pulse k) n x →
      x=binomial n k ∨ x+2=binomial n k ∨ x+2*min k (n-k)≤binomial n k) := by
  obtain ⟨next,wl⟩ := unit_and_left_switch left right
  refine ⟨by simpa [pulse_eval] using (inverse_top_spectrum (pulse k) n).1,next,?_,?_⟩
  · by_cases hk : k≤n-k
    · simpa only [Nat.min_eq_left hk] using wl
    · simpa only [Nat.min_eq_right (by omega : n-k≤k)] using right_switch_pair left right
  · intro x hx
    obtain ⟨f,rfl⟩ := (inverse_endpoint_iff ..).mp hx
    have id := inverse_loss_identity (pulse k) f n 0
    simp only [pulse_eval,Nat.zero_le,ite_eq_left,Nat.sub_zero] at id
    by_cases small : loss (inverse (pulse k) f) n 0 < min k (n-k)
    · have := pulse_small_loss left right f small
      omega
    · omega

/-- The three-value theorem gives a directly testable forbidden band from the
prime parity word and a single spatial entry at the beginning depth. -/
theorem not_gilbreath_of_prime_pulse_gap (s n k : Nat) (left : 2≤k) (right : k+2≤n)
    (bits : ∀ t, t≤n → bitRow h1 (s+t) 0 = pulse k t)
    (above : binomial n k < h s n+2*min k (n-k))
    (missTop : h s n ≠ binomial n k) (missNext : h s n+2 ≠ binomial n k) :
    ¬ GilbreathConjecture := by
  apply not_gilbreath_of_inverse_hole s n
  rintro ⟨a,edge,rflA⟩
  have w : Attains (pulse k) n (h s n) := ⟨a,fun t ht => (edge t ht).trans (bits t ht),rflA⟩
  rcases (single_pulse_top_three n k left right).2.2.2 (h s n) w with eq|eq|le
  · exact missTop eq
  · exact missNext eq
  · omega

end Conjecture.BoundaryContinuation
