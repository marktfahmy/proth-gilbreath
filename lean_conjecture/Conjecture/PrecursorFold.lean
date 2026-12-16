import Conjecture.RootLyapunov

namespace Conjecture.PrecursorFold
open RootLyapunov

-- A sample at the last fold contributes only if every intermediate value
-- meets its floor. The floor at index zero applies to the raw input.
def sample : List Nat → (Nat → Nat) → (Nat → Nat) → Nat → Nat
  | [], L, f, x => if x < L 0 then 0 else f x
  | c::cs, L, f, x =>
      if x < L 0 then 0 else sample cs (fun t => L (t+1)) f (absDiff c x)

def waste : Nat → (Nat → Nat) → Nat
  | 0, L => L 0
  | m+1, L => L 0 + 2*waste m (fun t => L (t+1))

abbrev Intervals := List (Nat × Nat)
def mass (I : Intervals) (f : Nat → Nat) :=
  (I.map (fun p => sumRange f p.1 p.2)).sum

private theorem cat (f : Nat → Nat) (a n k : Nat) :
    sumRange f a (n+k) = sumRange f a n + sumRange f (a+n) k := by
  induction k with
  | zero => simp [sumRange]
  | succ k ih =>
    rw [Nat.add_succ,sumRange,ih]
    conv => rhs; rhs; rw [sumRange]
    rw [Nat.add_assoc a,Nat.add_assoc]

private theorem shift (f g : Nat → Nat) (a b n : Nat)
    (e : ∀ j, j<n → f (a+j)=g (b+j)) : sumRange f a n = sumRange g b n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumRange,sumRange,ih (fun i hi => e i (by omega)),e n (by omega)]

private theorem trim (f : Nat → Nat) (a n L : Nat) :
    let t := min n (L-a)
    sumRange (fun x => if x<L then 0 else f x) a n = sumRange f (a+t) (n-t) := by
  let t := min n (L-a)
  let g := fun x => if x<L then 0 else f x
  have zero (k : Nat) (hk : k≤t) : sumRange g a k = 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [sumRange,ih (by omega)]
      simp [g,show a+k<L by omega]
  have split := cat g a t (n-t)
  rw [Nat.add_sub_of_le (by omega),zero t (by omega),Nat.zero_add] at split
  exact split.trans (shift _ _ _ _ _ (by intro j hj; simp [g,show ¬a+t+j<L by omega]; rfl))

private theorem reverse (c a n : Nat) (f : Nat → Nat) (bound : n≤c-a) :
    sumRange (fun x => f (absDiff c x)) a n = sumRange f (c-a-n+1) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumRange,ih (by omega)]
    have split := cat f (c-a-(n+1)+1) 1 n
    rw [Nat.add_comm 1 n,show c-a-(n+1)+1+1=c-a-n+1 by omega] at split
    have one (x : Nat) : sumRange f x 1=f x := by simp [sumRange]
    rw [split,one,Nat.add_comm]
    rw [show absDiff c (a+n)=c-a-(n+1)+1 by unfold absDiff; omega]

private theorem fold (c a n : Nat) (f : Nat → Nat) :
    let l := min n (c-a)
    sumRange (fun x => f (absDiff c x)) a n =
      sumRange f (c-a-l+1) l + sumRange f (a+l-c) (n-l) := by
  let l := min n (c-a)
  have split := cat (fun x => f (absDiff c x)) a l (n-l)
  rw [Nat.add_sub_of_le (by omega),reverse c a l f (by omega)] at split
  refine split.trans (congrArg (_ + ·) (shift _ _ _ _ _ ?_))
  intro j hj
  rw [show absDiff c (a+l+j) = a+l-c+j by unfold absDiff; omega]

/-- Simultaneous interval decomposition for every output test, with the
    loss charged before restricting the output to an arithmetic progression. -/
theorem distribution (cs : List Nat) (L : Nat → Nat) (a n : Nat) :
    ∃ I : Intervals, I.length ≤ 2^cs.length ∧
      n ≤ (I.map Prod.snd).sum + waste cs.length L ∧
      (I.map Prod.snd).sum ≤ n ∧
      ∀ f, sumRange (sample cs L f) a n = mass I f := by
  let t := min n (L 0-a)
  induction cs generalizing L a n with
  | nil =>
    refine ⟨[(a+t,n-t)],by simp,?_,?_,?_⟩
    · simp [waste]; omega
    · simp
    · intro f
      simpa [sample,mass] using trim f a n (L 0)
  | cons c cs ih =>
    let l := min (n-t) (c-(a+t))
    let R := fun i => L (i+1)
    obtain ⟨I,u,v,w,g⟩ := ih R (c-(a+t)-l+1) l
    obtain ⟨J,b,d,e,h⟩ := ih R (a+t+l-c) (n-t-l)
    refine ⟨I++J,?_,?_,?_,?_⟩
    · rw [List.length_append,List.length_cons,Nat.pow_succ]; omega
    · rw [List.map_append,List.sum_append,List.length_cons,waste]
      change n ≤ _ + (L 0+2*waste cs.length R)
      omega
    · rw [List.map_append,List.sum_append]; omega
    · intro f
      change sumRange (fun x => if x<L 0 then 0 else sample cs R f (absDiff c x)) a n = _
      rw [trim,fold]
      change sumRange _ (c-(a+t)-l+1) l + sumRange _ (a+t+l-c) (n-t-l) = _
      rw [g,h]
      simp only [mass,List.map_append,List.sum_append]

/-- A constant nonzero offset can protect all later full roots. -/
def Away (p b x : Nat) : Prop :=
  ∀ k, x+b ≤ p*k ∨ p*k+b ≤ x

private theorem reflect {p b x : Nat} (u : Away p b x) (j : Nat) :
    Away p b (absDiff x (p*j)) := by
  intro k
  unfold absDiff
  by_cases e : p*j ≤ x
  · have z := u (j+k)
    rw [Nat.mul_add] at z
    omega
  · by_cases f : k≤j
    · have z := u (j-k)
      rw [Nat.mul_sub] at z
      omega
    · have z := u 0
      rw [Nat.mul_zero] at z
      have := Nat.mul_le_mul_left p (show j≤k by omega)
      omega

/-- If row m is affine in the quotient y, the later rows are exact
    rescalings. A forbidden neighborhood of zero survives all later folds. -/
theorem lock (g y R : Nat → Nat) (m n a h b : Nat)
    (row : ∀ i, i≤n → d g m i = a+h*y i)
    (step : ∀ t, t<n → R (t+1) = absDiff (R t) (2*d g (m+1+t) 0))
    (init : Away (2*h) b (R 0)) :
    (∀ t i, i+t<n → d g (m+1+t) i = h*d y (1+t) i) ∧
    ∀ t, t≤n → Away (2*h) b (R t) ∧ b ≤ R t := by
  have eq (t i : Nat) (fit : i+t<n) : d g (m+1+t) i = h*d y (1+t) i := by
    rw [d_restart,d_restart y,scaled_cone _ (d y 1) t i h]
    intro j hj hk
    rw [d,row j (by omega),row (j+1) (by omega)]
    have drop (x y : Nat) : a+x-(a+y)=x-y := by omega
    simp only [d,absDiff,drop,Nat.mul_sub_left_distrib,Nat.mul_add]
  refine ⟨eq,?_⟩
  have aux (t : Nat) (ht : t≤n) : Away (2*h) b (R t) := by
    induction t with
    | zero => exact init
    | succ t ih =>
      rw [step t ht,eq t 0 (by omega),← Nat.mul_assoc]
      exact reflect (ih (by omega)) _
  intro t ht
  have u := aux t ht
  have z := u 0
  rw [Nat.mul_zero] at z
  exact ⟨u,by omega⟩

end Conjecture.PrecursorFold
