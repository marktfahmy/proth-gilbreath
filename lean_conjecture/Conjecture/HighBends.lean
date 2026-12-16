import Conjecture.BendWeight
import Conjecture.ExploreNewton

namespace Conjecture.HighBends
open ExploreNewton LucasWindow

-- The local Pascal split follows ExploreNewton. We keep the low terms
-- in a separate periodic component and bound the remaining degrees.
private theorem spread {p n} (move : Moves p n) (r t : Nat) (inside : r+t ≤ n) :
    p (r+t) ≤ p r ∧ p r ≤ p (r+t) + t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have := move.2 (r+t) (by omega)
    have := ih (by omega)
    rw [← Nat.add_assoc]
    omega

private theorem bounded {p n} (move : Moves p n) (r : Nat) (hr : r ≤ n) :
    p r ≤ n-r := by
  have e := (spread move r (n-r) (by omega)).2
  rwa [Nat.add_sub_of_le hr,move.1,Nat.zero_add] at e

private def atBit (a p : Nat → Nat) (m : Nat) := d a m (p m) % 2

private def start (p : Nat → Nat) (Q m : Nat) := Q-p m-1+(p m-p (m+1))

private def stop (p : Nat → Nat) (Q m : Nat) := Q-p (m+1)-1+(p m-p (m+1))

private def term (c x m i : Nat) := c * binomial (i+x) m

private theorem split_term {p n} (move : Moves p n) (a : Nat → Nat)
    (Q m i : Nat) (size : n<Q) (inside : m<n) :
    series a p Q 0 (m+1) i % 2 =
    (series a p Q 0 m i + term (atBit a p (m+1)) (start p Q m) m i +
      term (atBit a p (m+1)) (stop p Q m) (m+1) i) % 2 := by
  have h := bounded move m (by omega)
  have step := move.2 m inside
  simp only [series,Nat.zero_add,term,atBit,start,stop]
  by_cases eq : p m=p (m+1)
  · rw [show i+Q-p m = i+(Q-p m-1+(p m-p (m+1)))+1 by omega,binomial,
      show Q-p (m+1)-1+(p m-p (m+1))=Q-p m-1+(p m-p (m+1)) by omega,
      Nat.mul_add]
    omega
  · rw [show i+(Q-p (m+1)-1+(p m-p (m+1)))=i+Q-p m+1 by omega,binomial,
      show i+(Q-p m-1+(p m-p (m+1))) = i+Q-p m by omega,Nat.mul_add]
    omega


private def push (xs : List Atom) (c x t : Nat) :=
  if c=0 then xs else (x,t)::xs

private theorem push_spec (xs : List Atom) (c x t n : Nat) (h : c<2)
    (deg : t ≤ n) (fit : ∀ z ∈ xs, z.2 ≤ n) :
    (push xs c x t).length ≤ xs.length+1 ∧
    (∀ z ∈ push xs c x t, z.2 ≤ n) ∧
    ∀ i, value (push xs c x t) i%2 = (value xs i + term c x t i)%2 := by
  by_cases zero : c=0
  · simp [push,zero,term]
    exact fun a b h => fit (a,b) h
  · simp [push,show c=1 by omega,value,term,deg,Nat.add_comm]
    exact fun a b h => fit (a,b) h

private theorem term_per (c x t w i : Nat) (lt : t<2^w) :
    term c x t (i+2^w)%2 = term c x t i%2 := by
  simp only [term,show i+2^w+x=i+x+2^w by omega]
  rw [Nat.mul_mod,bin_period w _ _ lt,←Nat.mul_mod]

def score (W : Nat → Nat) : List Atom → Nat
  | [] => 0
  | (_,t)::xs => score W xs + W t

def toll (W a p : Nat → Nat) (w : Nat) : Nat → Nat
  | 0 => 0
  | 1 => 0
  | t+2 => toll W a p w (t+1) +
      if t+1 < 2^w ∨ event a p t = 0 then 0 else 2 * W (t+1)

private theorem push_cost (W : Nat → Nat) (ms : List Atom) (b x t : Nat) :
    score W (push ms b x t) ≤ score W ms + W t := by
  unfold push
  split <;> simp [score]

private theorem compress (W : Nat → Nat) {p n} (move : Moves p n) (a : Nat → Nat)
    (w Q m : Nat) (size : n<Q) (inside : m<n) :
    ∃ (u : Nat → Nat) (ms : List Atom),
      (∀ i,u (i+2^w)%2=u i%2) ∧
      (∀ z ∈ ms, z.2 ≤ n) ∧
      ms.length + 2*bendWork a p (min (2^w) (m+1)) ≤ 2*bendWork a p (m+1) ∧
      score W ms ≤ toll W a p w (m+1) ∧
      ∀ i, series a p Q 0 (m+1) i%2 =
        (u i + value ms i + term (atBit a p (m+1)) (stop p Q m) (m+1) i)%2 := by
  induction m with
  | zero =>
    refine ⟨fun _ => atBit a p 0 + atBit a p 1, [],fun _ => rfl,by simp,?_,by simp [score,toll],?_⟩
    · rw [Nat.min_eq_right (Nat.pow_pos (by decide))]
      simp
    intro i
    rw [split_term move a Q 0 i size inside]
    simp [value,term,bin_zero,series,atBit]
  | succ m ih =>
    obtain ⟨u,ms,hper,hdeg,hlen,hscore,e⟩ := ih (by omega)
    have form (i : Nat) := split_term move a Q (m+1) i size inside
    have high (h : 2^w ≤ m+1) :
        ms.length + 2*bendWork a p (min (2^w) (m+2)) ≤ 2*bendWork a p (m+1) := by
      rwa [show min (2^w) (m+2) = min (2^w) (m+1) by omega]
    by_cases lo : m+1<2^w
    · refine ⟨fun i => u i + term (atBit a p (m+1)) (stop p Q m) (m+1) i +
        term (atBit a p (m+2)) (start p Q (m+1)) (m+1) i,ms,?_,hdeg,?_,by simpa [toll,lo] using hscore,?_⟩
      · intro i
        have a₁ := term_per (atBit a p (m+1)) (stop p Q m) (m+1) w i lo
        have a₂ := term_per (atBit a p (m+2)) (start p Q (m+1)) (m+1) w i lo
        have := hper i
        dsimp only
        omega
      · rw [Nat.min_eq_right (show m+1+1≤2^w from lo)]
        rw [Nat.min_eq_right (Nat.le_of_lt lo)] at hlen
        omega
      · intro i
        have := e i
        rw [form,show m+1+1=m+2 by rfl]
        dsimp only
        omega
    have edge := high (by omega)
    by_cases quiet : event a p m=0
    · refine ⟨u,ms,hper,hdeg,by rw [bendWork,quiet]; omega,by simpa [toll,quiet] using hscore,fun i => ?_⟩
      have same : term (atBit a p (m+1)) (stop p Q m) (m+1) i =
          term (atBit a p (m+2)) (start p Q (m+1)) (m+1) i := by
        simp only [event,ite_eq_left_iff,Nat.one_ne_zero,imp_false,Decidable.not_not] at quiet
        unfold term atBit stop start
        rw [← quiet.1]
        rcases quiet.2 with z | straight
        · rw [z]; simp
        · rw [show p m - p (m+1)=p (m+1)-p (m+2) by omega]
      have old := e i
      rw [form,← same]
      omega
    · obtain ⟨b,d₁,h₁⟩ := push_spec ms (atBit a p (m+1)) (stop p Q m)
        (m+1) n (by unfold atBit; omega) (by omega) hdeg
      obtain ⟨c,d₂,h₂⟩ := push_spec _ (atBit a p (m+2)) (start p Q (m+1))
        (m+1) n (by unfold atBit; omega) (by omega) d₁
      refine ⟨u,_,hper,d₂,by rw [show m+1+1=m+2 by rfl,bendWork]; omega,?_,fun i => ?_⟩
      · rw [toll,ite_eq_right (by simp [lo,quiet])]
        exact Nat.le_trans (push_cost W _ _ _ _) (by
          have first := push_cost W ms (atBit a p (m+1)) (stop p Q m) (m+1)
          omega)
      have old := e i
      have first := h₁ i
      have second := h₂ i
      rw [form,show m+1+1=m+2 by rfl]
      omega


theorem expansion (W a p : Nat → Nat) (n m w : Nat)
    (move : Moves p n) (size : n<2^m) (pos : 0<n) :
    ∃ (u : Nat → Nat) (ms : List Atom),
      (∀ i, u (i+2^w)%2=u i%2) ∧ (∀ z ∈ ms, z.2 < 2^m) ∧
      ms.length ≤ 1+2*(bendWork a p n - bendWork a p (min (2^w) n)) ∧
      score W ms ≤ toll W a p w n + W n ∧
      ∀ i, i<n+1 → a i%2 = (u i + value ms i)%2 := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨u,ms,hper,hdeg,hlen,hscore,e⟩ := compress W move a w (2^m) n size (by omega)
    obtain ⟨l,deg,form⟩ := push_spec ms (atBit a p (n+1)) (stop p (2^m) n)
      (n+1) (n+1) (by unfold atBit; omega) (by omega) hdeg
    refine ⟨u,_,hper,fun z hz => Nat.lt_of_le_of_lt (deg z hz) size,?_,Nat.le_trans (push_cost W _ _ _ _) (Nat.add_le_add_right hscore _),?_⟩
    · change ms.length + 2*bendWork a p (min (2^w) (n+1)) ≤ 2*bendWork a p (n+1) at hlen
      omega
    intro i hi
    have E := moving_newton a p (n+1) m move size 0 (n+1) (by omega) i (by omega)
    rw [d,e] at E
    have f := form i
    omega

-- Pay only for events which survive removal of the initial dyadic degrees.
theorem budget (a p : Nat → Nat) (n m w k : Nat)
    (move : Moves p n) (size : n<2^m) (pos : 0<n)
    (take : Nat → Nat → Nat)
    (valid : ∀ r i, take r i ≠ 0 →
      2^w ≤ r ∧ i+r ≤ n ∧ take r i ≤ d a r i % 2) :
    ShiftMaskSum.slice m k (fun r => ShiftMaskMass.total (take r) (2^m)) ≤
      (1+2*(bendWork a p n - bendWork a p (min (2^w) n))) * (2^m * 6^k) := by
  obtain ⟨u,ms,hp,hdeg,hl,_,e⟩ := expansion (fun _ => 1) a p n m w move size pos
  refine Nat.le_trans (MovingFaces.restricted m k w (n+1) a u ms hdeg hp e take ?_)
    (Nat.mul_le_mul_right _ hl)
  intro r i h
  obtain ⟨b,hi,le⟩ := valid r i h
  exact ⟨b,by omega,le⟩


open ShiftMaskSum ShiftMaskMass

private theorem score_bound (m k : Nat) (ms : List Atom)
    (fit : ∀ y ∈ ms, y.2 < 2^m) :
    slice m k (mass (value ms) m) * 6^m ≤ score (BendWeight.weight m) ms * 6^k := by
  induction ms with
  | nil =>
    have h := MovingFaces.all_masks m k [] fit
    rw [List.length_nil,Nat.zero_mul] at h
    rw [Nat.eq_zero_of_le_zero h,Nat.zero_mul]
    exact Nat.zero_le _
  | cons x ms ih =>
    obtain ⟨a,t⟩ := x
    have ht : t<2^m := fit (a,t) (by simp)
    specialize ih (fun y hy => fit y (by simp [hy]))
    apply Nat.le_trans (Nat.mul_le_mul_right _ (list_step m k a t ms ht))
    rw [Nat.add_mul,score,Nat.add_mul,Nat.add_comm]
    exact Nat.add_le_add ih (BendWeight.count_decay m t k ht)

-- A bend at degree t is discounted by (11/12) to the number of its one bits.
theorem weighted (a p : Nat → Nat) (n m w k : Nat)
    (move : Moves p n) (size : n<2^m) (pos : 0<n)
    (take : Nat → Nat → Nat)
    (valid : ∀ r i, take r i ≠ 0 →
      2^w ≤ r ∧ i+r ≤ n ∧ take r i ≤ d a r i % 2) :
    slice m k (fun r => total (take r) (2^m)) * 6^m ≤
      (toll (BendWeight.weight m) a p w n + BendWeight.weight m n) * 6^k := by
  obtain ⟨u,ms,hp,hdeg,_,cost,e⟩ := expansion (BendWeight.weight m) a p n m w move size pos
  have sub := MovingFaces.subsample m k w (n+1) a u ms hp e take (by
    intro r i h
    obtain ⟨b,hi,le⟩ := valid r i h
    exact ⟨b,by omega,le⟩)
  exact Nat.le_trans (Nat.mul_le_mul_right _ sub)
    (Nat.le_trans (score_bound m k ms hdeg) (Nat.mul_le_mul_right _ cost))

end Conjecture.HighBends
