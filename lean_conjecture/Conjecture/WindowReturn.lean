import Conjecture.BoundaryPairs

namespace Conjecture.WindowReturn
open BoundaryPairs

/-- Charge visits at both ends in the same proportions as the two-fold bound. -/
def cost : List Nat → Nat → Int
  | [], _ => 0
  | a::w, r =>
    let s := absDiff r (2*a)
    (r:Int)-s + 6*hit r + 2*hit s + cost w s

def scan (w : List Nat) : Nat → Int
  | 0 => cost w 1
  | n+1 => min (scan w n) (cost w (2*(n+1)+1))

def best (w : List Nat) := scan w (w.sum+1)

private theorem ray (w : List Nat) (r : Nat) (h : 2*w.sum+3 ≤ r) :
    cost w r = 2*(w.sum : Int) := by
  induction w generalizing r with
  | nil => simp [cost]
  | cons a w ih =>
    rw [List.sum_cons] at h
    have e : absDiff r (2*a) = r-2*a := by unfold absDiff; omega
    rw [cost,e,ih _ (by omega),List.sum_cons]
    unfold hit
    split <;> split <;> omega

private theorem scan_le (w : List Nat) (n i : Nat) (h : i ≤ n) :
    scan w n ≤ cost w (2*i+1) := by
  induction n with
  | zero =>
    have : i=0 := by omega
    rw [this]; exact Int.le_refl _
  | succ n ih =>
    rw [scan]
    by_cases e : i=n+1
    · rw [e]; omega
    · have := ih (by omega); omega

theorem le_cost (w : List Nat) (r : Nat) (odd : r%2=1) :
    best w ≤ cost w r := by
  unfold best
  by_cases h : r/2 ≤ w.sum+1
  · have := scan_le w _ _ h
    rwa [show 2*(r/2)+1=r by omega] at this
  · rw [ray w r (by omega)]
    have := scan_le w (w.sum+1) (w.sum+1) (Nat.le_refl _)
    rwa [ray w _ (by omega)] at this

theorem attained (w : List Nat) :
    ∃ r, r%2=1 ∧ r ≤ 2*w.sum+3 ∧ best w = cost w r := by
  suffices ∀ n, ∃ r, r%2=1 ∧ r ≤ 2*n+1 ∧ scan w n = cost w r by
    obtain ⟨r,o,b,e⟩ := this (w.sum+1)
    exact ⟨r,o,by omega,e⟩
  intro n
  induction n with
  | zero => exact ⟨1,rfl,by decide,rfl⟩
  | succ n ih =>
    obtain ⟨r,o,b,e⟩ := ih
    rw [scan]
    by_cases l : scan w n ≤ cost w (2*(n+1)+1)
    · exact ⟨r,o,by omega,by omega⟩
    · exact ⟨2*(n+1)+1,by omega,by omega,by omega⟩

theorem join (u v : List Nat) : best u + best v ≤ best (u++v) := by
  have aux (w : List Nat) (r : Nat) (odd : r%2=1) :
      cost w r + best v ≤ cost (w++v) r := by
    induction w generalizing r with
    | nil => simpa [cost] using le_cost v r odd
    | cons x xs ih =>
      have := ih (absDiff r (2*x)) (by unfold absDiff; omega)
      rw [List.cons_append, cost, cost]; omega
  obtain ⟨r,o,_,e⟩ := attained (u++v)
  have := aux u r o
  have := le_cost u r o
  omega

theorem pair (a b : Nat) : 2*pairGain a b ≤ best [a,b] := by
  obtain ⟨r,o,_,e⟩ := attained [a,b]
  have := pair_step r _ _ a b o rfl rfl
  rw [e,cost,cost,cost]
  omega

/-- Every word of zeros and threes is neutral for the optimal charge. -/
theorem neutral (w : List Nat) (ok : ∀ a ∈ w, a=0 ∨ a=3) :
    best w=0 := by
  have aux (r : Nat) (odd : r%2=1) : 0 ≤ cost w r ∧ cost w 3=0 := by
    induction w generalizing r with
    | nil => simp [cost]
    | cons x xs ih =>
      have e := ok x (by simp)
      have sub := ih (fun a h => ok a (by simp [h])) (absDiff r (2*x))
        (by unfold absDiff; omega)
      have eq : absDiff 3 (2*x)=3 := by unfold absDiff; omega
      constructor
      · rw [cost]
        have nonneg := sub.1
        unfold hit absDiff at *
        split <;> split <;> omega
      · rw [cost,eq,sub.2]; rfl
  obtain ⟨r,o,_,e⟩ := attained w
  have := aux r o
  have := le_cost w 3 (by decide)
  omega

def window (z : Nat → Nat) (i : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => z i :: window z (i+1) n

def account (R : Nat → Nat) (i : Nat) : Int :=
  8*visits R i + 2*hit (R i) - R i

theorem block (R z : Nat → Nat) (odd : ∀ n, R n%2=1)
    (step : ∀ n, R (n+1)=absDiff (R n) (2*z n)) (i n : Nat) :
    best (window z i n) ≤ account R (i+n) - account R i := by
  have h : cost (window z i n) (R i) = account R (i+n) - account R i := by
    induction n generalizing i with
    | zero => simp [window,cost]
    | succ n ih =>
      rw [window,cost,← step i,ih,show i+1+n=i+(n+1) by omega]
      unfold account
      rw [show visits R (i+1)=visits R i + hit (R i) from rfl]
      omega
  exact Int.le_trans (le_cost _ _ (odd i)) (Int.le_of_eq h)

def totalFrom (f : Nat → Int) (i : Nat) : Nat → Int
  | 0 => 0
  | n+1 => totalFrom f i n + f (i+n)

theorem overlap (R z : Nat → Nat) (odd : ∀ n, R n%2=1)
    (step : ∀ n, R (n+1)=absDiff (R n) (2*z n)) (m k : Nat) :
    totalFrom (fun i => best (window z i k)) 0 m ≤
      totalFrom (account R) m k - totalFrom (account R) 0 k := by
  have shift (i : Nat) : totalFrom (account R) (i+1) k =
      totalFrom (account R) i k + account R (i+k) - account R i := by
    induction k with
    | zero => simp [totalFrom]
    | succ k ih =>
      rw [totalFrom,totalFrom,ih,show i+1+k=i+(k+1) by omega]; omega
  induction m with
  | zero => simp [totalFrom]
  | succ m ih =>
    have := block R z odd step m k
    rw [totalFrom, Nat.zero_add, shift]
    omega


/-- The first difference in adjacent inputs recovers the two-step balance
normalization at every window size at least two. -/
def balanced (z : Nat → Nat) (i k : Nat) : Int :=
  best (window z i k) + 2*((z (i+1) : Int)-z i)

private theorem telescope (z : Nat → Nat) (m k : Nat) :
    totalFrom (fun i => balanced z i k) 0 m =
    totalFrom (fun i => best (window z i k)) 0 m + 2*((z m : Int)-z 0) := by
  induction m with
  | zero => simp [totalFrom]
  | succ m ih => rw [totalFrom,ih,totalFrom,Nat.zero_add,balanced]; omega

/-- A verified initial interval removes the endpoint cost exactly.
No condition on later input sizes or on spacing between visits is needed. -/
theorem balance_bound (R z : Nat → Nat) (odd : ∀ n, R n%2=1)
    (step : ∀ n, R (n+1)=absDiff (R n) (2*z n)) (m k : Nat)
    (wide : 2 ≤ k) (init : ∀ j, j < k → R j = 1) (first : z 0 = 1) :
    totalFrom (fun i => balanced z i k) 0 m ≤ 8*(k:Int)*visits R m := by
  have hc (j : Nat) : hit (R j) ≤ 1 := by unfold hit; split <;> omega
  have shift (j : Nat) (hj : j < k) : visits R (m+j) ≤ visits R m + visits R j := by
    induction j with
    | zero => simp [visits]
    | succ j ih =>
      have := ih (by omega)
      have := hc (m+j)
      rw [← Nat.add_assoc,show visits R (m+j+1)=visits R (m+j)+hit (R (m+j)) from rfl,show visits R (j+1)=visits R j+hit (R j) from rfl,init j (by omega),show hit 1=1 by rfl]
      omega
  have endcost (l : Nat) (le : l ≤ k) (lo : 2 ≤ l) :
      totalFrom (account R) m l - totalFrom (account R) 0 l + 2*((z m : Int)-z 0) ≤
        8*(l:Int)*visits R m := by
    induction l with
    | zero => omega
    | succ l ih =>
      by_cases two : l=1
      · subst l
        have e := step m
        have := hc m
        have := hc (m+1)
        simp only [totalFrom, account, Nat.zero_add, Nat.add_zero,
          show R 0=1 from init _ (by omega),show R 1=1 from init _ (by omega),
          show hit 1=1 by rfl, show visits R (m+1)=visits R m+hit (R m) from rfl,
          show visits R 1=1 by rw [visits,visits,init _ (by omega)]; rfl,
          show visits R 0=0 from rfl]
        unfold absDiff at e
        omega
      · have prev := ih (by omega) (by omega)
        have := shift l (by omega)
        have := hc (m+l)
        have := odd (m+l)
        rw [totalFrom,totalFrom, Nat.zero_add,account,account,
          init l (by omega),show hit 1=1 by rfl, Int.natCast_succ l,
          Int.mul_add, Int.add_mul, Int.mul_one]
        omega
  have := endcost k (Nat.le_refl _) wide
  have := overlap R z odd step m k
  rw [telescope]
  omega

private theorem zeros (n r : Nat) (w : List Nat) :
    cost (List.replicate n 0 ++ w) r = 8*(n:Int)*hit r + cost w r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, cost, show absDiff r (2*0) = r by
      simp [absDiff], ih, Int.natCast_succ, Int.mul_add, Int.add_mul]
    omega

/-- Exact charge for an isolated input with arbitrary zero padding. -/
theorem padded (a b H : Nat) (big : 3 ≤ H) :
    best (List.replicate a 0 ++ H :: List.replicate b 0) = 2*(3-(H:Int)) := by
  have e (r : Nat) : cost (List.replicate b 0) r = 8*(b:Int)*hit r := by
    simpa [cost] using zeros b r []
  have up := le_cost (List.replicate a 0 ++ H :: List.replicate b 0) 3 (by decide)
  rw [zeros,cost,e,show absDiff 3 (2*H) = 2*H-3 by unfold absDiff; omega,
    show hit 3=0 by rfl, show hit (2*H-3)=0 by unfold hit; split <;> omega,
    Int.mul_zero,Int.mul_zero] at up
  obtain ⟨r,o,_,v⟩ := attained (List.replicate a 0 ++ H :: List.replicate b 0)
  have nn (j s : Nat) : 0 ≤ 8*(j:Int)*hit s := by
    unfold hit
    split <;> simp <;> omega
  have l := nn a r
  have t := nn b (absDiff r (2*H))
  rw [zeros,cost,e] at v
  have step : 2*(3-(H:Int)) ≤ (r:Int) - absDiff r (2*H) + 6*hit r + 2*hit (absDiff r (2*H)) := by
    unfold hit absDiff
    split <;> split <;> omega
  omega

/-- Two separated inputs give strictly more than every proper segmentation,
at every separation. -/
theorem separated (n H : Nat) (big : 4 ≤ H) :
    best (H :: (List.replicate n 0 ++ [H-1])) = 2 := by
  have u := le_cost (H :: (List.replicate n 0 ++ [H-1])) 5 (by decide)
  have up : best (H :: (List.replicate n 0 ++ [H-1])) ≤ 2 := by
    have e : absDiff 5 (2*H) = 2*H-5 := by unfold absDiff; omega
    have f : absDiff (2*H-5) (2*(H-1)) = 3 := by unfold absDiff; omega
    have g : hit (2*H-5)=0 := by unfold hit; split <;> omega
    rw [cost,e,zeros,cost,f,cost,show hit 5=0 by rfl,g,show hit 3=0 by rfl,Int.mul_zero] at u
    omega
  obtain ⟨r,o,_,e⟩ := attained (H :: (List.replicate n 0 ++ [H-1]))
  have h := pair_step r (absDiff r (2*H)) (absDiff (absDiff r (2*H)) (2*(H-1)))
    H (H-1) o rfl rfl
  have gain1 : 1 ≤ pairGain H (H-1) := by
    unfold pairGain
    rw [show (H : Int)-(↑(H-1):Int)=1 by omega, show gain 1=1 by rfl]; omega
  have nn : 0 ≤ 8*(n:Int)*hit (absDiff r (2*H)) := by
    unfold hit
    split <;> simp <;> omega
  rw [cost,zeros,cost,cost] at e
  omega

end Conjecture.WindowReturn
