import Conjecture.Pascal
import Conjecture.DiagonalDivergence

namespace Conjecture.ExploreNewton

/-- The given positions move towards one of the two parents at each step. -/
def Moves (p : Nat → Nat) (n : Nat) : Prop :=
  p n = 0 ∧ ∀ s < n, p (s+1) ≤ p s ∧ p s ≤ p (s+1) + 1

/-- Length m+1 Newton expansion, starting at row r.  The coefficient of degree
t+1 uses the observed bit at r+t+1 and the origin at r+t. -/
def series (a p : Nat → Nat) (Q r : Nat) : Nat → Nat → Nat
  | 0, _ => d a r (p r) % 2
  | t+1, i => series a p Q r t i +
      (d a (r+t+1) (p (r+t+1)) % 2) * binomial (i + Q - p (r+t)) (t+1)

private theorem bin_far {i t : Nat} (h : i < t) : binomial i t = 0 := by
  induction i generalizing t with
  | zero => cases t with
    | zero => omega
    | succ => rfl
  | succ i ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [binomial, ih (by omega), ih (by omega)]

private theorem bin_zero (i : Nat) : binomial i 0 = 1 := by cases i <;> rfl

private theorem bin_derivative (t r i : Nat) :
    d (fun j => binomial j t) r i =
      if r ≤ t then binomial i (t-r) else 0 := by
  induction r generalizing i with
  | zero => simp [d]
  | succ r ih =>
    rw [d,ih,ih]
    by_cases less : r<t
    · rw [ite_eq_left (by omega),ite_eq_left (by omega),ite_eq_left (by omega),
        show t-r=t-(r+1)+1 by omega,binomial]
      unfold absDiff
      omega
    · by_cases eq : r=t
      · subst r
        simp [bin_zero,absDiff]
      · simp [show ¬ r≤t by omega,show ¬ r+1≤t by omega,absDiff]

private theorem bin_period (w i t : Nat) (h : t < 2^w) :
    binomial (i+2^w) t % 2 = binomial i t % 2 := by
  have e := frobenius_jump (fun j => binomial j t) w 0 i
  rw [Nat.zero_add,bin_derivative,ite_eq_right (by omega),d,d] at e
  omega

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

private theorem on_path {p n} (move : Moves p n) (a : Nat → Nat)
    (w r m : Nat) (size : n < 2^w) (inside : r+m ≤ n) :
    series a p (2^w) r m (p r) % 2 = d a r (p r) % 2 := by
  induction m with
  | zero => simp [series]
  | succ m ih =>
    have s := spread move r m (by omega)
    have e := bin_period w (p r - p (r+m)) (m+1) (by omega)
    rw [bin_far (show p r - p (r+m) < m+1 by omega)] at e
    rw [series, show p r + 2^w - p (r+m) = p r - p (r+m) + 2^w by omega,
      Nat.add_mod,Nat.mul_mod,e,Nat.mul_zero,ih (by omega)]
    omega

private theorem advance {p n} (move : Moves p n) (a : Nat → Nat)
    (w r m i : Nat) (size : n < 2^w) (inside : r+m+1 ≤ n) :
    series a p (2^w) r (m+1) (i+1) =
      series a p (2^w) r (m+1) i + series a p (2^w) (r+1) m i := by
  induction m with
  | zero =>
    have := bounded move r (by omega)
    simp only [series,Nat.add_zero,show i+1+2^w-p r=i+2^w-p r+1 by omega,
      binomial,bin_zero,Nat.mul_add,Nat.mul_one]
    omega
  | succ m ih =>
    have := bounded move (r+(m+1)) (by omega)
    have idx : r+1+m=r+(m+1) := by omega
    rw [series,ih (by omega)]
    conv => rhs; lhs; rw [series]
    conv => rhs; rhs; rw [series]
    rw [idx,show i+1+2^w-p (r+(m+1))=i+2^w-p (r+(m+1))+1 by omega,
      binomial,Nat.mul_add]
    omega

private theorem same_row (b c : Nat → Nat) (m j : Nat) (hj : j≤m)
    (at_j : b j%2=c j%2)
    (diff : ∀ i<m, (b i+b (i+1))%2=(c i+c (i+1))%2) :
    ∀ i≤m, b i%2=c i%2 := by
  have back (k : Nat) (hk : k≤j) : b (j-k)%2=c (j-k)%2 := by
    induction k with
    | zero => exact at_j
    | succ k ih =>
      have e := diff (j-(k+1)) (by omega)
      rw [show j-(k+1)+1=j-k by omega] at e
      have := ih (by omega)
      omega
  intro i hi
  induction i with
  | zero => simpa using back j (Nat.le_refl _)
  | succ i ih =>
    have := diff i (by omega)
    have := ih (by omega)
    omega

/-- Moving Newton interpolation at every cut.  The triangular array of all bits
in the cone is determined by one observation per row along any monotone path. -/
theorem moving_newton (a p : Nat → Nat) (n w : Nat) (move : Moves p n) (size : n < 2^w)
    (r m : Nat) (height : r+m=n) :
    ∀ i≤m, d a r i % 2 = series a p (2^w) r m i % 2 := by
  induction m generalizing r with
  | zero =>
    have : p r = 0 := by have := bounded move r (by omega); omega
    intro i hi
    simp [series,show i=0 by omega,this]
  | succ m ih =>
    apply same_row _ _ _ (p r) (by have := bounded move r (by omega); omega)
    · exact (on_path move a w r (m+1) size (by omega)).symm
    · intro i hi
      have e := ih (r+1) (by omega) i (by omega)
      rw [d,absDiff_bit] at e
      rw [advance move a w r m i size (by omega)]
      omega

private theorem lucas (w x d : Nat) :
    binomial x d % 2 =
      (binomial (x%2^w) (d%2^w) * binomial (x/2^w) (d/2^w)) % 2 := by
  have pos : 0 < 2^w := Nat.pow_pos (by decide)
  induction x using Nat.strongRecOn generalizing d with
  | ind x ih =>
    by_cases xlow : x<2^w
    · rw [Nat.mod_eq_of_lt xlow,Nat.div_eq_of_lt xlow]
      by_cases dlow : d<2^w
      · simp [Nat.div_eq_of_lt dlow,Nat.mod_eq_of_lt dlow,binomial]
      · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt
          (Nat.div_pos (Nat.le_of_not_gt dlow) pos))
        rw [hk,binomial,bin_far (show x<d by omega),Nat.mul_zero]
    · obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_gt xlow)
      subst x
      rw [Nat.add_mod_right,Nat.add_div_right _ pos]
      by_cases dlow : d<2^w
      · rw [bin_period w i d dlow, ih i (by omega) d, Nat.div_eq_of_lt dlow,
          bin_zero,bin_zero]
      · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_gt dlow)
        subst d
        have jump := frobenius_jump (fun j => binomial j (k+2^w)) w 0 i
        rw [Nat.zero_add,bin_derivative,ite_eq_left (by omega),Nat.add_sub_cancel,d,d] at jump
        rw [ih i (by omega) k,ih i (by omega) (k+2^w),
          Nat.add_mod_right,Nat.add_div_right _ pos] at jump
        rw [Nat.add_mod_right,Nat.add_div_right _ pos,binomial,Nat.mul_add]
        omega

private abbrev Atom := Nat × Nat

private def val : List Atom → Nat → Nat
  | [], _ => 0
  | (a,d)::ms, i => binomial (i+a) d + val ms i

private def thin (w r : Nat) : List Atom → List Atom
  | [] => []
  | (a,d)::ms =>
    if binomial ((r+a)%2^w) (d%2^w) % 2 = 0 then thin w r ms
    else ((r+a)/2^w,d/2^w)::thin w r ms

private theorem thin_eq (w r i : Nat) (ms : List Atom) :
    val ms (2^w*i+r) % 2 = val (thin w r ms) i % 2 := by
  induction ms with
  | nil => rfl
  | cons h ms ih =>
    obtain ⟨a,d⟩ := h
    have pos : 0<2^w := Nat.pow_pos (by decide)
    rw [val,Nat.add_mod, ih, Nat.add_assoc,lucas w (2^w*i+(r+a)),
      Nat.mul_add_mod, Nat.mul_add_div pos, Nat.mul_mod,thin]
    split
    · next e => rw [e,Nat.zero_mul]; omega
    · next e =>
        rw [show binomial ((r+a)%2^w) (d%2^w)%2=1 by omega,Nat.one_mul,val]
        omega

private theorem thin_le (w r : Nat) (ms : List Atom) : (thin w r ms).length ≤ ms.length := by
  induction ms with
  | nil => exact Nat.le_refl _
  | cons h ms ih =>
    obtain ⟨a,d⟩ := h
    simp only [thin,List.length_cons]
    split <;> (try simp only [List.length_cons]) <;> omega

private theorem thin_lt (w r : Nat) (ms : List Atom) (a d : Nat) (hd : (a,d) ∈ ms)
    (off : d%2^w≠0) (zero : (r+a)%2^w=0) : (thin w r ms).length < ms.length := by
  induction ms with
  | nil => simp at hd
  | cons h ms ih =>
    obtain ⟨x,k⟩ := h
    simp only [thin,List.length_cons]
    rcases List.mem_cons.mp hd with eq|mem
    · cases eq
      have := thin_le w r ms
      rw [zero,bin_far (by omega),ite_eq_left (by decide)]
      omega
    · have := ih mem
      split <;> (try simp only [List.length_cons]) <;> omega

private def flips (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m+1 => flips f m + (if f m%2 = f (m+1)%2 then 0 else 1)

private theorem flips_sub (f g : Nat → Nat) (m : Nat) :
    flips (fun i => f i + g i) m ≤ flips f m + flips g m := by
  induction m with
  | zero => simp [flips]
  | succ m ih =>
    simp only [flips]
    split <;> split <;> split <;> omega

private theorem flips_atom (w a d m : Nat) (off : d%2^w=0) (hm : m<2^w) :
    flips (fun i => binomial (i+a) d) m ≤ (m+a)/2^w - a/2^w := by
  induction m with
  | zero => simp [flips]
  | succ m ih =>
    have lt := Nat.div_le_div_right (c:=2^w) (show m+a ≤ m+1+a by omega)
    have base := Nat.div_le_div_right (c:=2^w) (show a≤m+a by omega)
    rw [flips]
    split
    · omega
    · next ne =>
      have diff : (m+a)/2^w ≠ (m+1+a)/2^w := by
        intro eq
        apply ne
        rw [lucas w (m+a),lucas w (m+1+a),off,bin_zero,bin_zero,eq]
      omega

private theorem flips_bound (w m : Nat) (hm : m<2^w) (ms : List Atom)
    (good : ∀ a d, (a,d) ∈ ms → d%2^w=0) : flips (val ms) m ≤ ms.length := by
  induction ms with
  | nil =>
    induction m with
    | zero => simp [flips]
    | succ m ih =>
      rw [flips,ite_eq_left (by rfl)]
      omega
  | cons h ms ih =>
    obtain ⟨a,d⟩ := h
    have pos : 0 < 2^w := Nat.pow_pos (by decide)
    have lt := Nat.div_le_div_right (c:=2^w) (show m+a ≤ a+2^w by omega)
    rw [Nat.add_div_right _ pos] at lt
    have e := flips_atom w a d m (good a d (by simp)) hm
    have u := ih (fun x k hx => good x k (List.mem_cons_of_mem _ hx))
    have v := flips_sub (fun i => binomial (i+a) d) (val ms) m
    change flips (fun i => binomial (i+a) d + val ms i) m ≤ ms.length+1
    omega

private def Rich (f : Nat → Nat) : Prop :=
  ∀ (b c s r : Nat), b<2 → 0<s → ∃ i, c ≤ i ∧ f (s*i+r)%2=b

private theorem rich_thin {f} (rich : Rich f) (w r : Nat) :
    Rich (fun j => f (2^w*j+r)) := by
  intro b c s k hb hs
  have pos : 0 < 2^w := Nat.pow_pos (by decide)
  obtain ⟨i,lo,h⟩ := rich b c (2^w*s) (2^w*k+r) hb (Nat.mul_pos pos hs)
  exact ⟨i,lo,by simpa only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc] using h⟩

private theorem flips_up (f : Nat → Nat) {m n : Nat} (le : m≤n) :
    flips f m ≤ flips f n ∧ (flips f m = flips f n → f m%2=f n%2) := by
  induction n with
  | zero => simp [show m=0 by omega]
  | succ n ih =>
    by_cases small : m≤n
    · obtain ⟨h,eq⟩ := ih small
      rw [flips]
      split <;> omega
    · simp [show m=n+1 by omega]

private theorem flips_rich {f} (rich : Rich f) (k : Nat) : ∃ n, k ≤ flips f n := by
  induction k with
  | zero => exact ⟨0,Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨n,h⟩ := ih
    obtain ⟨i,hi,e⟩ := rich (1-f n%2) n 1 0 (by omega) (by decide)
    simp only [Nat.one_mul,Nat.add_zero] at e
    obtain ⟨le,eq⟩ := flips_up f hi
    exact ⟨i,by omega⟩

private theorem flips_match (f g : Nat → Nat) {m : Nat} (h : ∀ i≤m, f i%2=g i%2) :
    flips f m = flips g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [flips, h m (by omega),h (m+1) (by omega),ih (fun i hi => h i (by omega))]

private theorem finite_bound (P : Nat → Nat → Prop) (good : ∀ r, ∃ n, P r n) (R : Nat) :
    ∃ N, ∀ r<R, ∃ n, n≤N ∧ P r n := by
  induction R with
  | zero => exact ⟨0,fun r hr => False.elim (by omega)⟩
  | succ R ih =>
    obtain ⟨N,hN⟩ := ih
    obtain ⟨x,hx⟩ := good R
    refine ⟨max x N,fun r hr => ?_⟩
    by_cases low : r<R
    · obtain ⟨n,hn,e⟩ := hN r low
      exact ⟨n,by omega,e⟩
    · exact ⟨x,by omega,by rwa [show r=R by omega]⟩

private def Reject (f : Nat → Nat) (k n : Nat) : Prop :=
  ∀ ms : List Atom, (∀ i≤n, f i%2=val ms i%2) → k<ms.length

private theorem mask_growth (f : Nat → Nat) (rich : Rich f) (k : Nat) :
    ∃ N, Reject f k N := by
  induction k generalizing f with
  | zero =>
    obtain ⟨j,_,one⟩ := rich 1 0 1 0 (by decide) (by decide)
    simp only [Nat.one_mul,Nat.add_zero] at one
    refine ⟨j,fun ms same => ?_⟩
    cases ms with
    | nil => have := same j (by omega); simp [val,one] at this
    | cons => simp
  | succ k ih =>
    obtain ⟨w,fl⟩ := flips_rich rich (k+2)
    have pos : 0<2^w := Nat.pow_pos (by decide)
    have lt : w<2^w := Nat.lt_two_pow_self
    obtain ⟨M,hM⟩ := finite_bound
      (fun r => Reject (fun i => f (2^w*i+r)) k)
      (fun r => ih _ (rich_thin rich w r)) (2^w)
    refine ⟨2^w*M+2^w,fun ms same => ?_⟩
    by_cases bad : ∃ a d, (a,d) ∈ ms ∧ d%2^w≠0
    · obtain ⟨a,d,mem,off⟩ := bad
      let r := (2^w - a%2^w)%2^w
      have hr : r<2^w := Nat.mod_lt _ pos
      have e : (r+a)%2^w=0 := by
        dsimp [r]
        rw [Nat.mod_add_mod,Nat.add_mod]
        have h := Nat.mod_lt a pos
        by_cases z : a%2^w=0
        · simp [z]
        · rw [Nat.mod_eq_of_lt (show 2^w-a%2^w<2^w by omega)]
          rw [Nat.sub_add_cancel (by omega),Nat.mod_self]
      obtain ⟨n,hn,h⟩ := hM r hr
      have less := thin_lt w r ms a d mem off e
      have lower := h (thin w r ms) (by
        intro i hi
        have hi' := Nat.mul_le_mul_left (2^w) (show i≤M by omega)
        exact (same (2^w*i+r) (by omega)).trans (thin_eq w r i ms))
      omega
    · have good : ∀ a d, (a,d) ∈ ms → d%2^w=0 := by
        intro a d h
        exact Classical.byContradiction (fun e => bad ⟨a,d,h,e⟩)
      have bound := flips_bound w w lt ms good
      have eq := flips_match f (val ms) (m:=w) (fun i hi => same i (by omega))
      omega

private theorem prime_rich (runs : DiagonalDivergence.TwoColorRuns) : Rich primeColor := by
  intro b c s r hb hs
  obtain ⟨k,hk,h⟩ := runs s (s*c+r) (2*b+1) (by omega)
  let i := (k-r+s-1)/s
  have hi : c≤i := (Nat.le_div_iff_mul_le hs).mpr (by rw [Nat.mul_comm]; omega)
  have eq : (k-r+s-1)%s+s*i=k-r+s-1 := Nat.mod_add_div _ _
  have l := Nat.mod_lt (k-r+s-1) hs
  have at_i := h (s*i+r-k) (by omega)
  rw [show k+(s*i+r-k)+1=s*i+r+1 by omega] at at_i
  exact ⟨i,hi,by unfold primeColor; omega⟩

/-- Number of odd observations through the supplied depth, including both ends. -/
def pathWeight (a p : Nat → Nat) : Nat → Nat
  | 0 => a (p 0)%2
  | t+1 => pathWeight a p t + d a (t+1) (p (t+1)) % 2

private theorem expand {p n} (move : Moves p n) (a : Nat → Nat)
    (w m : Nat) (size : n < 2^w) (inside : m ≤ n) :
    ∃ ms : List Atom, ms.length=pathWeight a p m ∧
      ∀ i, val ms i%2=series a p (2^w) 0 m i%2 := by
  induction m with
  | zero =>
    by_cases zero : a (p 0)%2=0
    · exact ⟨[],by simp [pathWeight,zero],fun i => by simp [val,series,d,zero]⟩
    · have one : a (p 0)%2=1 := by omega
      exact ⟨[(0,0)],by simp [pathWeight,one],fun i => by simp [val,series,d,one,bin_zero]⟩
  | succ m ih =>
    obtain ⟨ms,len,match_ms⟩ := ih (by omega)
    by_cases zero : d a (m+1) (p (m+1)) % 2=0
    · refine ⟨ms,by simp [pathWeight,zero,len],fun i => ?_⟩
      simp [series,zero,match_ms]
    · have one : d a (m+1) (p (m+1)) % 2=1 := by omega
      refine ⟨(2^w-p m,m+1)::ms,by simp [pathWeight,one,len],fun i => ?_⟩
      have := bounded move m (by omega)
      simp only [val,series,Nat.zero_add,one,Nat.one_mul,
        show i+(2^w-p m)=i+2^w-p m by omega]
      have := match_ms i
      omega

private def extend (p : Nat → Nat) (s : Nat) := p (s-1)

private theorem extend_move {p n} (move : Moves p n) : Moves (extend p) (n+1) := by
  refine ⟨by simpa [extend] using move.1,fun s hs => ?_⟩
  cases s with
  | zero => simp [extend]
  | succ s => simpa [extend] using move.2 s (by omega)

private theorem extend_weight (p : Nat → Nat) (n : Nat) :
    pathWeight primeColor (extend p) (n+1) =
      primeColor (p 0)%2 + pathWeight h1 p n := by
  induction n with
  | zero =>
    have := halfRow_color 0 (p 0)
    rw [bitRow_exact] at this
    change h1 (p 0)%2 = d primeColor 1 (p 0)%2 at this
    simp [pathWeight,extend,this]
  | succ n ih =>
    rw [pathWeight,ih,pathWeight,← Nat.add_assoc]
    have e := halfRow_color (n+1) (p (n+1))
    rw [bitRow_exact] at e
    change d h1 (n+1) (p (n+1))%2 = _ at e
    simp [extend,e]

/-- Every route from the tip of a sufficiently large anchored prime triangle to its
base observes arbitrarily many odd cells. The choices of direction are unrestricted. -/
theorem prime_all_paths (runs : DiagonalDivergence.TwoColorRuns) (K : Nat) :
    ∃ N, ∀ n ≥ N, ∀ p, Moves p n → K ≤ pathWeight h1 p n := by
  obtain ⟨N,rej⟩ := mask_growth primeColor (prime_rich runs) K
  refine ⟨N,fun n hn p move => ?_⟩
  have size : n+1 < 2^(n+1) := Nat.lt_two_pow_self
  obtain ⟨ms,len,eq⟩ := expand (extend_move move) primeColor (n+1) (n+1) size (Nat.le_refl _)
  rw [extend_weight] at len
  have large := rej ms (by
    intro i hi
    have e := moving_newton primeColor (extend p) (n+1) (n+1)
      (extend_move move) size 0 (n+1) (by omega) i (by omega)
    exact e.trans (eq i).symm)
  omega

private theorem extend_any (a p : Nat → Nat) (n : Nat) :
    pathWeight a (extend p) (n+1) = a (p 0)%2 + pathWeight (d a 1) p n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pathWeight,ih,pathWeight,← Nat.add_assoc,← d_restart]
    simp [extend,Nat.add_comm 1 (n+1)]

/-- Sample any progression of the prime colors and then take a parity gradient.
All paths in the resulting triangle have unbounded weight uniformly in the depth. -/
theorem sampled_all_paths (runs : DiagonalDivergence.TwoColorRuns) (K s a : Nat) (hs : 0<s) :
    ∃ N, ∀ n ≥ N, ∀ p, Moves p n →
      K ≤ pathWeight (d (fun i => primeColor (s*i+a)) 1) p n := by
  let f := fun i => primeColor (s*i+a)
  have rich : Rich f := by
    intro b c q r hb hq
    obtain ⟨i,lo,h⟩ := prime_rich runs b c (s*q) (s*r+a) hb (Nat.mul_pos hs hq)
    exact ⟨i,lo,by simpa only [f,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc] using h⟩
  obtain ⟨N,rej⟩ := mask_growth f rich K
  refine ⟨N,fun n hn p move => ?_⟩
  have size : n+1 < 2^(n+1) := Nat.lt_two_pow_self
  obtain ⟨ms,len,eq⟩ := expand (extend_move move) f (n+1) (n+1) size (Nat.le_refl _)
  rw [extend_any] at len
  have large := rej ms (by
    intro i hi
    have e := moving_newton f (extend p) (n+1) (n+1)
      (extend_move move) size 0 (n+1) (by omega) i (by omega)
    exact e.trans (eq i).symm)
  change K ≤ pathWeight (d f 1) p n
  omega

/-- Count a change of parity, or a turn with both later observed values odd.
The index t refers to the three rows t,t+1,t+2. -/
def event (a p : Nat → Nat) (t : Nat) : Nat :=
  let b := d a (t+1) (p (t+1)) % 2
  let c := d a (t+2) (p (t+2)) % 2
  if b=c ∧ (b=0 ∨ p t+p (t+2)=2*p (t+1)) then 0 else 1

def bendWork (a p : Nat → Nat) : Nat → Nat
  | 0 => 0
  | 1 => 0
  | t+2 => bendWork a p (t+1) + event a p t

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

private theorem add_term (ms : List Atom) (c x m : Nat) (h : c<2) :
    ∃ ns : List Atom, ns.length ≤ ms.length+1 ∧
      ∀ i, val ns i%2=(val ms i + term c x m i)%2 := by
  by_cases zero : c=0
  · exact ⟨ms,by omega,fun i => by simp [term,zero]⟩
  · exact ⟨(x,m)::ms,by simp,fun i => by simp [term,show c=1 by omega,val,Nat.add_comm]⟩

private theorem compressed {p n} (move : Moves p n) (a : Nat → Nat)
    (Q m : Nat) (size : n<Q) (inside : m<n) :
    ∃ ms : List Atom, ms.length ≤ 2+2*bendWork a p (m+1) ∧
      ∀ i, series a p Q 0 (m+1) i % 2 =
        (val ms i + term (atBit a p (m+1)) (stop p Q m) (m+1) i) % 2 := by
  induction m with
  | zero =>
    obtain ⟨ms,hms,e⟩ := add_term [] (atBit a p 0) 0 0 (by unfold atBit; omega)
    obtain ⟨ns,hns,u⟩ := add_term ms (atBit a p 1) (start p Q 0) 0
      (by unfold atBit; omega)
    refine ⟨ns,by simp only [List.length_nil] at hms; omega,fun i => ?_⟩
    have first := e i
    simp only [val,term,bin_zero,Nat.mul_one,Nat.zero_add] at first
    have second := u i
    rw [split_term move a Q 0 i size inside]
    simp only [Nat.zero_add]
    rw [series]
    unfold atBit at first second ⊢
    omega
  | succ m ih =>
    obtain ⟨ms,hms,e⟩ := ih (by omega)
    by_cases quiet : event a p m=0
    · refine ⟨ms,by rw [bendWork,quiet]; omega,fun i => ?_⟩
      have same : term (atBit a p (m+1)) (stop p Q m) (m+1) i =
          term (atBit a p (m+2)) (start p Q (m+1)) (m+1) i := by
        simp only [event,ite_eq_left_iff,Nat.one_ne_zero,imp_false,Decidable.not_not] at quiet
        unfold term atBit stop start
        rw [← quiet.1]
        rcases quiet.2 with z | straight
        · rw [z]
          simp
        · rw [show p m - p (m+1)=p (m+1)-p (m+2) by omega]
      have form := e i
      rw [split_term move a Q (m+1) i size inside,← same]
      omega
    · obtain ⟨ns,hns,u⟩ := add_term ms (atBit a p (m+1)) (stop p Q m) (m+1)
        (by unfold atBit; omega)
      obtain ⟨ls,hls,v⟩ := add_term ns (atBit a p (m+2)) (start p Q (m+1)) (m+1)
        (by unfold atBit; omega)
      refine ⟨ls,by rw [bendWork]; omega,fun i => ?_⟩
      have form := e i
      have prev := u i
      have curr := v i
      rw [split_term move a Q (m+1) i size inside,show m+1+1=m+2 by rfl]
      omega

private theorem shift_event (p : Nat → Nat) (m : Nat) :
    event primeColor (extend p) (m+1)=event h1 p m := by
  have a := halfRow_color (m+1) (p (m+1))
  have b := halfRow_color (m+2) (p (m+2))
  rw [bitRow_exact] at a b
  change d h1 (m+1) (p (m+1))%2 = _ at a
  change d h1 (m+2) (p (m+2))%2 = _ at b
  simp only [event,extend,a,b]
  rfl

private theorem shift_bend (p : Nat → Nat) (n : Nat) :
    bendWork primeColor (extend p) (n+1) ≤ bendWork h1 p n + 1 := by
  induction n with
  | zero => simp [bendWork]
  | succ n ih =>
    cases n with
    | zero => simp [bendWork,event]; split <;> decide
    | succ m =>
      rw [bendWork,shift_event]
      conv => rhs; lhs; rw [bendWork]
      omega

/-- A path must change parity or turn while observing odd entries arbitrarily
many times. Straight runs of odd values contribute only their two endpoints. -/
theorem prime_bending (runs : DiagonalDivergence.TwoColorRuns) (K : Nat) :
    ∃ N, ∀ n ≥ N, ∀ p, Moves p n → K ≤ bendWork h1 p n := by
  obtain ⟨N,rej⟩ := mask_growth primeColor (prime_rich runs) (2*K+5)
  refine ⟨N,fun n hn p move => ?_⟩
  have size : n+1 < 2^(n+1) := Nat.lt_two_pow_self
  obtain ⟨ms,len,eq⟩ := compressed (extend_move move) primeColor _ n size (by omega)
  obtain ⟨ns,hlen,form⟩ := add_term ms (atBit primeColor (extend p) (n+1))
    (stop (extend p) (2^(n+1)) n) (n+1) (by unfold atBit; omega)
  have big := rej ns (by
    intro i hi
    have e := moving_newton primeColor (extend p) (n+1) (n+1)
      (extend_move move) size 0 (n+1) (by omega) i (by omega)
    exact (e.trans (eq i)).trans (form i).symm)
  have := shift_bend p n
  omega

end Conjecture.ExploreNewton

namespace Conjecture.ExploreNewton

private def liftAtoms (D : Nat) (ms : List Atom) : List Atom :=
  ms.map (fun x => (x.1,x.2+D))

private theorem lift_atoms (w i : Nat) (ms : List Atom) :
    (val (liftAtoms (2^w) ms) i + val (liftAtoms (2^w) ms) (i+2^w))%2 =
      val ms i%2 := by
  induction ms with
  | nil => rfl
  | cons x ms ih =>
    obtain ⟨a,dg⟩ := x
    have h := frobenius_jump (fun j => binomial j (dg+2^w)) w 0 (i+a)
    rw [Nat.zero_add,bin_derivative,ite_eq_left (by omega),Nat.add_sub_cancel,d,d] at h
    simp only [liftAtoms,List.map_cons,val,show i+2^w+a=i+a+2^w by omega]
    unfold liftAtoms at ih
    omega

private def tag (w j : Nat) : List Atom → Nat
  | [] => 0
  | (a,d)::ms => 4*tag w j ms +
    2*(binomial (j+a/2^w) (d/2^w)%2) + binomial (j+a/2^w+1) (d/2^w)%2

private theorem tag_lt (w j : Nat) (ms : List Atom) : tag w j ms < 4^ms.length := by
  induction ms with
  | nil => simp [tag]
  | cons x ms ih =>
    obtain ⟨a,d⟩ := x
    rw [tag,List.length_cons,Nat.pow_succ]; omega

private theorem tag_eq (w j k i : Nat) (hi : i < 2^w) (ms : List Atom)
    (same : tag w j ms = tag w k ms) :
    val ms (2^w*j+i)%2 = val ms (2^w*k+i)%2 := by
  induction ms with
  | nil => rfl
  | cons x ms ih =>
    obtain ⟨a,d⟩ := x
    have pos : 0 < 2^w := Nat.pow_pos (by decide)
    rw [tag,tag] at same
    have bound : a/2^w ≤ (i+a)/2^w := Nat.div_le_div_right (by omega)
    have upper : (i+a)/2^w ≤ a/2^w+1 := by
      rw [← Nat.add_div_right a pos]
      exact Nat.div_le_div_right (by omega)
    have eq : binomial (j+(i+a)/2^w) (d/2^w)%2 =
        binomial (k+(i+a)/2^w) (d/2^w)%2 := by
      rcases (show (i+a)/2^w=a/2^w ∨ (i+a)/2^w=a/2^w+1 by omega) with h|h
      · rw [h]; omega
      · rw [h,← Nat.add_assoc,← Nat.add_assoc]; omega
    rw [val,val,Nat.add_mod,Nat.add_mod _ (val ms (2^w*k+i)),ih (by omega),
      Nat.add_assoc (2^w*j),Nat.add_assoc (2^w*k),
      lucas w (2^w*j+(i+a)),lucas w (2^w*k+(i+a)),Nat.mul_add_mod,Nat.mul_add_mod,
      Nat.mul_add_div pos,Nat.mul_add_div pos,Nat.mul_mod,
      Nat.mul_mod _ (binomial (k+(i+a)/2^w) _),eq]

private theorem clash (M : Nat) (f : Nat → Nat) (range : ∀ i, i ≤ M → f i < M) :
    ∃ j k, j < k ∧ k ≤ M ∧ f j = f k := by
  induction M generalizing f with
  | zero => have := range 0 (by omega); omega
  | succ m ih =>
    by_cases hit : ∃ i, i ≤ m ∧ f i=f (m+1)
    · obtain ⟨i,hi,e⟩ := hit; exact ⟨i,m+1,by omega,by omega,e⟩
    have ne : ∀ i, i ≤ m → f i ≠ f (m+1) := fun i h e => hit ⟨i,h,e⟩
    let g := fun i => if f i < f (m+1) then f i else f i-1
    have small : ∀ i, i ≤ m → g i < m := by
      intro i h
      have := ne i h
      have := range i (by omega)
      have := range (m+1) (by omega)
      unfold g; split <;> omega
    obtain ⟨j,k,lt,le,eq⟩ := ih g small
    have := ne j (by omega)
    have := ne k (by omega)
    refine ⟨j,k,lt,by omega,?_⟩
    unfold g at eq; split at eq <;> split at eq <;> omega


/-- A sparse path description above the cut forces exactly repeated
blocks of prime colors at the corresponding dyadic scale. -/
theorem cut_repetition (w n K : Nat) (p : Nat → Nat) (move : Moves p (n+1))
    (few : bendWork (h (2^w-1)) p (n+1) ≤ K)
    (fit : 2^w*(4^(3+2*K)+2) ≤ n+1) :
    ∃ j k, 1 ≤ j ∧ j < k ∧ k ≤ 4^(3+2*K)+1 ∧
      ∀ i, i < 2^w → primeColor (2^w*j+i)%2 = primeColor (2^w*k+i)%2 := by
  let a := h (2^w-1)
  let Q := 2^(n+1)
  have size : n+1 < Q := Nat.lt_two_pow_self
  obtain ⟨ms,len,eq⟩ := compressed move a Q n size (by omega)
  obtain ⟨ns,hlen,form⟩ := add_term ms (atBit a p (n+1))
    (stop p Q n) (n+1) (by unfold atBit; omega)
  let bs := liftAtoms (2^w) ns
  have bn : bs.length ≤ 3+2*K := by
    simp only [bs,liftAtoms,List.length_map]
    unfold a at len; omega
  let B := 4^(3+2*K)
  have bound : ∀ j, j ≤ B → tag w (j+1) bs < B := by
    intro j _
    exact Nat.lt_of_lt_of_le (tag_lt w (j+1) bs) (Nat.pow_le_pow_right (by decide) bn)
  obtain ⟨j,k,jk,kb,matchTag⟩ := clash B _ bound
  refine ⟨j+1,k+1,by omega,by omega,by unfold B at kb; omega,?_⟩
  intro i hi
  have period : ∀ l, l ≤ B+1 →
      (primeColor (2^w*l+i)+val bs (2^w*l+i))%2 = (primeColor i+val bs i)%2 := by
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
      intro hl
      let x := 2^w*l+i
      have le : x ≤ n+1 := by
        have tmp := Nat.mul_le_mul_left (2^w) (show l+1 ≤ B+2 by omega)
        rw [Nat.mul_succ] at tmp
        change 2^w*(B+2) ≤ n+1 at fit
        unfold x; omega
      have interp := moving_newton a p (n+1) (n+1) move size 0 (n+1) (by omega) x le
      have edge : h (2^w-1) x%2 = val ns x%2 := (interp.trans (eq x)).trans (form x).symm
      rw [mersenne_halfRow_bit] at edge
      have rel : (val bs x + val bs (x+2^w))%2=val ns x%2 := lift_atoms w x ns
      have old : (primeColor x + val bs x)%2 = (primeColor i+val bs i)%2 := ih (by omega)
      rw [show 2^w*(l+1)+i=x+2^w by unfold x; rw [Nat.mul_succ]; omega]
      omega
  have e := tag_eq w (j+1) (k+1) i hi bs matchTag
  have := period (j+1) (by omega)
  have := period (k+1) (by omega)
  omega

end Conjecture.ExploreNewton

