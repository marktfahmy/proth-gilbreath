import Conjecture.Pascal
namespace Conjecture.LucasWindow

theorem bin_far {i t : Nat} (h : i < t) : binomial i t = 0 := by
  induction i generalizing t with
  | zero => cases t with
    | zero => omega
    | succ => rfl
  | succ i ih => cases t with
    | zero => omega
    | succ t => rw [binomial,ih (by omega),ih (by omega)]

theorem bin_zero (i : Nat) : binomial i 0 = 1 := by cases i <;> rfl

theorem bin_derivative (t r i : Nat) : d (fun j => binomial j t) r i =
    if r ≤ t then binomial i (t-r) else 0 := by
  induction r generalizing i with
  | zero => simp [d]
  | succ r ih =>
    rw [d,ih,ih]
    by_cases less : r<t
    · rw [ite_eq_left (by omega),ite_eq_left (by omega),ite_eq_left (by omega),
        show t-r=t-(r+1)+1 by omega,binomial]
      unfold absDiff; omega
    · by_cases eq : r=t
      · subst r; simp [bin_zero,absDiff]
      · simp [show ¬r≤t by omega,show ¬r+1≤t by omega,absDiff]

theorem bin_period (w i t : Nat) (h : t < 2^w) :
    binomial (i+2^w) t % 2 = binomial i t % 2 := by
  have e := frobenius_jump (fun j => binomial j t) w 0 i
  rw [Nat.zero_add,bin_derivative,ite_eq_right (by omega),d,d] at e
  omega

theorem lucas (w x t : Nat) : binomial x t % 2 =
    (binomial (x%2^w) (t%2^w) * binomial (x/2^w) (t/2^w)) % 2 := by
  have pos : 0 < 2^w := Nat.pow_pos (by decide)
  induction x using Nat.strongRecOn generalizing t with
  | ind x ih =>
    by_cases xlow : x<2^w
    · rw [Nat.mod_eq_of_lt xlow,Nat.div_eq_of_lt xlow]
      by_cases tlow : t<2^w
      · simp [Nat.div_eq_of_lt tlow,Nat.mod_eq_of_lt tlow,binomial]
      · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt
          (Nat.div_pos (Nat.le_of_not_gt tlow) pos))
        rw [hk,binomial,bin_far (show x<t by omega),Nat.mul_zero]
    · obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_gt xlow)
      subst x
      rw [Nat.add_mod_right,Nat.add_div_right _ pos]
      by_cases tlow : t<2^w
      · rw [bin_period w i t tlow,ih i (by omega) t,Nat.div_eq_of_lt tlow,bin_zero,bin_zero]
      · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_gt tlow)
        subst t
        have jump := frobenius_jump (fun j => binomial j (k+2^w)) w 0 i
        rw [Nat.zero_add,bin_derivative,ite_eq_left (by omega),Nat.add_sub_cancel,d,d] at jump
        rw [ih i (by omega) k,ih i (by omega) (k+2^w),
          Nat.add_mod_right,Nat.add_div_right _ pos] at jump
        rw [Nat.add_mod_right,Nat.add_div_right _ pos,binomial,Nat.mul_add]
        omega

abbrev Atom := Nat × Nat

def value : List Atom → Nat → Nat
  | [], _ => 0
  | (a,t)::ms, i => binomial (i+a) t + value ms i

def tag (w r j : Nat) : List Atom → Nat
  | [] => 0
  | (a,t)::ms => 4*tag w r j ms +
      2*(binomial (j+(r+a)/2^w) (t/2^w)%2) +
      binomial (j+(r+a)/2^w+1) (t/2^w)%2

theorem tag_lt (w r j : Nat) (ms : List Atom) : tag w r j ms < 4^ms.length := by
  induction ms with
  | nil => simp [tag]
  | cons x ms ih => obtain ⟨a,t⟩ := x; rw [tag,List.length_cons,Nat.pow_succ]; omega

theorem tag_eq_window (w r j k i : Nat) (hi : i < 2^w) (ms : List Atom)
    (same : tag w r j ms = tag w r k ms) :
    value ms (2^w*j+r+i)%2 = value ms (2^w*k+r+i)%2 := by
  induction ms with
  | nil => rfl
  | cons x ms ih =>
    obtain ⟨a,t⟩ := x
    have pos : 0 < 2^w := Nat.pow_pos (by decide)
    rw [tag,tag] at same
    have bound : (r+a)/2^w ≤ (i+(r+a))/2^w := Nat.div_le_div_right (by omega)
    have upper : (i+(r+a))/2^w ≤ (r+a)/2^w+1 := by
      rw [← Nat.add_div_right (r+a) pos]
      exact Nat.div_le_div_right (by omega)
    have eq : binomial (j+(i+(r+a))/2^w) (t/2^w)%2 =
        binomial (k+(i+(r+a))/2^w) (t/2^w)%2 := by
      rcases (show (i+(r+a))/2^w=(r+a)/2^w ∨ (i+(r+a))/2^w=(r+a)/2^w+1 by omega) with h|h
      · rw [h]; omega
      · rw [h,← Nat.add_assoc,← Nat.add_assoc]; omega
    rw [value,value,Nat.add_mod,Nat.add_mod _ (value ms (2^w*k+r+i)),ih (by omega),
      show 2^w*j+r+i+a=2^w*j+(i+(r+a)) by omega,
      show 2^w*k+r+i+a=2^w*k+(i+(r+a)) by omega,
      lucas w (2^w*j+(i+(r+a))),lucas w (2^w*k+(i+(r+a))),
      Nat.mul_add_mod,Nat.mul_add_mod,Nat.mul_add_div pos,Nat.mul_add_div pos,
      Nat.mul_mod,Nat.mul_mod _ (binomial (k+(i+(r+a))/2^w) _),eq]
def signature (w P : Nat) (ms : List Atom) (x : Nat) : Nat :=
  4^ms.length * (P*(x%2^w)+x%P) + tag w (x%2^w) (x/2^w) ms

theorem signature_lt (w P : Nat) (hp : 0 < P) (ms : List Atom) (x : Nat) :
    signature w P ms x < 4^ms.length * (P*2^w) := by
  have hb : 0 < 2^w := Nat.pow_pos (by decide)
  have ht := tag_lt w (x%2^w) (x/2^w) ms
  have hr := Nat.mod_lt x hb
  have hphase := Nat.mod_lt x hp
  have hm := Nat.mul_le_mul_left P (Nat.succ_le_of_lt hr)
  rw [Nat.mul_succ] at hm
  have hmeta : P*(x%2^w)+x%P < P*2^w := by omega
  have hm₂ := Nat.mul_le_mul_left (4^ms.length) (Nat.succ_le_of_lt hmeta)
  rw [Nat.mul_succ] at hm₂
  unfold signature
  omega

theorem signature_fields (w P : Nat) (hp : 0 < P) (ms : List Atom) (x y : Nat)
    (h : signature w P ms x = signature w P ms y) :
    x%2^w = y%2^w ∧ x%P = y%P ∧
      tag w (x%2^w) (x/2^w) ms = tag w (y%2^w) (y/2^w) ms := by
  have hM : 0 < 4^ms.length := Nat.pow_pos (by decide)
  have hx := tag_lt w (x%2^w) (x/2^w) ms
  have hy := tag_lt w (y%2^w) (y/2^w) ms
  have hmeta := congrArg (fun z => z / 4^ms.length) h
  simp only [signature,Nat.mul_add_div hM,Nat.div_eq_of_lt hx,Nat.div_eq_of_lt hy,Nat.add_zero] at hmeta
  have hr := congrArg (fun z => z / P) hmeta
  simp only [Nat.mul_add_div hp,Nat.div_eq_of_lt (Nat.mod_lt x hp),
    Nat.div_eq_of_lt (Nat.mod_lt y hp),Nat.add_zero] at hr
  have hphase := congrArg (fun z => z % P) hmeta
  simp only [Nat.mul_add_mod,Nat.mod_mod] at hphase
  have ht := congrArg (fun z => z % 4^ms.length) h
  simp only [signature,Nat.mul_add_mod,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] at ht
  exact ⟨hr,hphase,ht⟩

theorem signature_eq_word (w P : Nat) (hp : 0 < P) (ms : List Atom)
    (u : Nat → Nat) (hu : ∀ x y, x%P = y%P → u x%2 = u y%2)
    (x y : Nat) (h : signature w P ms x = signature w P ms y) :
    ∀ i, i < 2^w → (u (x+i) + value ms (x+i))%2 =
      (u (y+i) + value ms (y+i))%2 := by
  obtain ⟨hr,hphase,ht⟩ := signature_fields w P hp ms x y h
  intro i hi
  rw [← hr] at ht
  have he := tag_eq_window w (x%2^w) (x/2^w) (y/2^w) i hi ms ht
  have hx := Nat.mod_add_div x (2^w)
  have hy := Nat.mod_add_div y (2^w)
  have ex : 2^w*(x/2^w)+x%2^w+i=x+i := by omega
  have ey : 2^w*(y/2^w)+x%2^w+i=y+i := by omega
  rw [ex,ey] at he
  have hephase : (x+i)%P=(y+i)%P := by
    calc
      (x+i)%P = (x%P+i%P)%P := Nat.add_mod x i P
      _ = (y%P+i%P)%P := by rw [hphase]
      _ = (y+i)%P := (Nat.add_mod y i P).symm
  have hue := hu (x+i) (y+i) hephase
  omega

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

theorem distinct_windows_bound (w P L : Nat) (hp : 0 < P) (ms : List Atom)
    (u : Nat → Nat) (hu : ∀ x y, x%P = y%P → u x%2 = u y%2)
    (starts : Nat → Nat)
    (distinct : ∀ j k, j < L → k < L →
      (∀ i, i < 2^w → (u (starts j+i)+value ms (starts j+i))%2 =
        (u (starts k+i)+value ms (starts k+i))%2) → j = k) :
    L ≤ 4^ms.length * (P*2^w) := by
  by_cases h : L ≤ 4^ms.length * (P*2^w)
  · exact h
  · obtain ⟨j,k,hjk,hk,he⟩ := clash (4^ms.length * (P*2^w))
      (fun i => signature w P ms (starts i)) (by
        intro i hi
        exact signature_lt w P hp ms (starts i))
    have hjL : j < L := by omega
    have hkL : k < L := by omega
    have heq := distinct j k hjL hkL (signature_eq_word w P hp ms u hu (starts j) (starts k) he)
    omega

end Conjecture.LucasWindow
