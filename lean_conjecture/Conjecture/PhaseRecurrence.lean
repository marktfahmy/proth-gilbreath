import Conjecture.Residues
import Conjecture.PhaseEight
import Conjecture.PrimeLandmarks

namespace Conjecture.PhaseRecurrence

/-- Sampling both axes at a power-of-two stride commutes with parity evolution. -/
private theorem stride (a : Nat → Nat) (w r n j : Nat) :
    d (fun k => d a r (2^w*k)) n j % 2 = d a (r+2^w*n) (2^w*j) % 2 := by
  induction n generalizing j with
  | zero => simp [d]
  | succ n ih =>
    rw [d, absDiff_bit, ih, ih, Nat.mul_succ _ j, Nat.mul_succ _ n, ← Nat.add_assoc, frobenius_jump]

private theorem phase_rigid (y : Nat → Nat) (b N : Nat)
    (tail : ∀ n, N≤n → d y n 0%2=b)
    (runs : ∀ K, ∃ s, 0<s ∧ ∀ j<K, y (s+j)%2=0) :
    ∀ n, d y n 0%2=b := by
  have zeros (j t : Nat) (ht : N≤t) : d y t (j+1)%2=0 := by
    induction j generalizing t with
    | zero =>
      have next := tail (t+1) (by omega)
      rw [d,absDiff_bit,tail t ht] at next
      have := tail t ht
      omega
    | succ j ih =>
      have next := ih (t+1) (by omega)
      rw [d,absDiff_bit,ih t ht] at next
      omega
  let P := 2^(N+1)
  have large : N<P := Nat.lt_trans (by omega : N<N+1) Nat.lt_two_pow_self
  have per (k : Nat) (hk : 0<k) : y k%2=y (k+P)%2 := by
    have z := zeros (k-1) P (by omega)
    rw [Nat.sub_add_cancel (by omega : 1≤k)] at z
    have jump := frobenius_jump y (N+1) 0 k
    rw [Nat.zero_add] at jump
    change d y P k%2=(y k%2+y (k+P)%2)%2 at jump
    omega
  obtain ⟨s,hs,run⟩ := runs P
  have after (j : Nat) : y (s+j)%2=0 := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      by_cases small : j<P
      · exact run j small
      · have eq := per (s+(j-P)) (by omega)
        rw [show s+(j-P)+P=s+j by omega] at eq
        exact eq.symm.trans (ih (j-P) (by omega))
  have back (m : Nat) : ∀ k, 0<k → s≤k+m → y k%2=0 := by
    induction m with
    | zero =>
      intro k hk enough
      simpa [Nat.add_sub_cancel' (by omega : s≤k)] using after (k-s)
    | succ m ih =>
      intro k hk enough
      exact (per k hk).trans (ih (k+P) (by omega) (by omega))
  have initial (j : Nat) (hj : 0<j) : y j%2=0 := back s j hj (by omega)
  have vanished (n j : Nat) (hj : 0<j) : d y n j%2=0 := by
    induction n generalizing j with
    | zero => exact initial j hj
    | succ n ih => rw [d,absDiff_bit,ih j hj,ih (j+1) (by omega)]
  have unchanged (n : Nat) : d y n 0%2=y 0%2 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [d,absDiff_bit,ih,vanished n 1 (by decide)]; omega
  intro n
  exact (unchanged n).trans ((unchanged N).symm.trans (tail N (Nat.le_refl N)))

private theorem even_cone (a : Nat → Nat) (r i : Nat)
    (ev : ∀ j, j≤r → a (i+j)%2=0) : d a r i%2=0 := by
  induction r generalizing i with
  | zero => simpa [d] using ev 0 (by decide)
  | succ r ih =>
    rw [d,absDiff_bit,ih i (fun j hj => ev j (by omega)),
      ih (i+1) (fun j hj => by simpa [Nat.add_assoc,Nat.add_comm 1 j] using ev (j+1) (by omega))]

/-- The single residue class used for long runs of consecutive primes. -/
def OneRuns : Prop :=
  ∀ L, ∃ n, ∀ j<L, nthPrime (n+j+1)%4=1

private theorem grid_zeros (runs : OneRuns) (w r K : Nat) :
    ∃ s, 0<s ∧ ∀ j<K, h r (2^w*(s+j))%2=0 := by
  let P := 2^w
  have pos : 0<P := Nat.pow_pos (by decide)
  obtain ⟨n,word⟩ := runs (P*(K+1)+r+2)
  let s := n/P+1
  have div := Nat.mod_add_div n P
  have rem := Nat.mod_lt n pos
  have loc : n≤P*s ∧ P*s≤n+P := by dsimp [s]; rw [Nat.mul_succ]; omega
  have color (k : Nat) (lo : n≤k) (hi : k<n+P*(K+1)+r+2) : primeColor k%2=0 := by
    have z := word (k-n) (by omega)
    rw [Nat.add_sub_cancel' lo] at z
    unfold primeColor
    omega
  refine ⟨s,Nat.zero_lt_succ _,?_⟩
  intro j hj
  apply even_cone
  intro t ht
  rw [halfGap_color]
  have bound := Nat.mul_le_mul_left P (Nat.le_of_lt hj)
  change (primeColor (P*(s+j)+t)%2+primeColor (P*(s+j)+t+1)%2)%2=0
  have width : P*(K+1)=P*K+P := Nat.mul_succ P K
  rw [Nat.mul_add, color _ (by omega) (by omega), color _ (by omega) (by omega)]

/-- A constant temporal parity tail on a dyadic progression fixes its entire
history. The prime input is the long-run statement for residue one modulo four. -/
theorem prime_phase_rigid (runs : OneRuns) (w r b N : Nat)
    (tail : ∀ k, N≤k → h (r+2^w*k) 0%2=b) :
    ∀ k, h (r+2^w*k) 0%2=b := by
  let y := fun j => h r (2^w*j)
  have grid (k : Nat) : d y k 0%2=h (r+2^w*k) 0%2 := by
    simpa only [Nat.mul_zero, y, h] using stride h1 w r k 0
  have ev (K : Nat) : ∃ s, 0<s ∧ ∀ j<K, y (s+j)%2=0 := grid_zeros runs w r K
  intro k
  exact (grid k).symm.trans (phase_rigid y b N (fun n hn => (grid n).trans (tail n hn)) ev k)

/-- The full root cannot make the same strict rise on every sufficiently late
visit to a dyadic phase that has already exhibited two half-root parities. -/
theorem no_repeating_rise (runs : OneRuns) (w a l u : Nat)
    (mixed : ∃ k j, h (a+2^w*k) 0%2≠h (a+2^w*j) 0%2) (rise : l<u) :
    ¬ ∃ N, ∀ k, N≤k →
      d nthPrime (a+2^w*k+1) 0=l ∧ d nthPrime (a+2^w*k+2) 0=u := by
  rintro ⟨N,both⟩
  have fixed (k : Nat) (hk : N≤k) : h (a+2^w*k) 0%2=(u+l)/2%2 := by
    obtain ⟨v,v'⟩ := both k hk
    have step := prime_left_step (a+2^w*k)
    rw [v,v',absDiff] at step
    omega
  have all := prime_phase_rigid runs w a _ N fixed
  obtain ⟨k,j,ne⟩ := mixed
  exact ne ((all k).trans (all j).symm)

/-- A dyadic period on the full root forces constancy if every phase already
contains two distinct half-root parities. -/
private theorem period_constant (runs : OneRuns) (w T : Nat)
    (mixed : ∀ a, a<2^w → ∃ k j, h (a+2^w*k) 0%2≠h (a+2^w*j) 0%2)
    (period : ∀ t, T≤t → d nthPrime (t+2^w+1) 0=d nthPrime (t+1) 0) :
    ∀ t, T≤t → d nthPrime (t+1) 0=d nthPrime (T+1) 0 := by
  let P := 2^w
  have pos : 0<P := Nat.pow_pos (by decide)
  let L := fun n => d nthPrime (n+1) 0
  have cycle (t k : Nat) (ht : T≤t) : L (t+P*k)=L t := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact (period _ (by omega)).trans ih
  have down (t : Nat) (ht : T≤t) : L (t+1)≤L t := by
    apply Nat.le_of_not_gt
    intro up
    let a := t%P
    have ha : a<P := Nat.mod_lt _ pos
    have split : a+P*(t/P)=t := Nat.mod_add_div _ _
    apply no_repeating_rise runs w a (L t) (L (t+1)) (mixed a ha) up
    refine ⟨t/P,fun k hk => ?_⟩
    have e : a+2^w*k=t+P*(k-t/P) := by
      calc
        a+P*k = a+P*(t/P+(k-t/P)) := by rw [Nat.add_sub_cancel' hk]
        _ = t+P*(k-t/P) := by rw [Nat.mul_add, ← Nat.add_assoc, split]
    rw [e]
    refine ⟨cycle t _ ht,?_⟩
    change L (t+P*(k-t/P)+1)=L (t+1)
    rw [show t+P*(k-t/P)+1=t+1+P*(k-t/P) by omega]
    exact cycle (t+1) _ (by omega)
  have desc (s j : Nat) (hs : T≤s) : L (s+j)≤L s := by
    induction j with
    | zero => simp
    | succ j ih => exact Nat.le_trans (down (s+j) (by omega)) ih
  have eq (s : Nat) (hs : T≤s) : L (s+1)=L s := by
    apply Nat.le_antisymm (down s hs)
    have back := desc (s+1) (P-1) (by omega)
    rw [show s+1+(P-1)=s+P by omega] at back
    have cp : L (s+P)=L s := period s hs
    exact cp ▸ back
  intro t ht
  have fromT (j : Nat) : L (T+j)=L T := by
    induction j with
    | zero => rfl
    | succ j ih => exact (eq (T+j) (by omega)).trans ih
  simpa only [Nat.add_sub_cancel' ht] using fromT (t-T)

/-- Nontrivial constant full roots force divisibility of a whole fixed
half-gap row. A monochromatic prime string followed by an exit rules this out. -/
def ClassExits : Prop :=
  ∀ q r, 2≤q → ∃ m w,
    (∀ j, j≤r → nthPrime (m+1+j)%(2*q)=nthPrime (m+1)%(2*q)) ∧
    nthPrime (m+1+r+w)%(2*q)≠nthPrime (m+1)%(2*q)

/-- Mixed phases in a prime prefix exclude a nonunit full root on any tail
with that dyadic period, using the displayed prime-string inputs. -/
theorem dyadic_period_unit (ones : OneRuns) (exits : ClassExits) (w : Nat)
    (mixed : ∀ a, a<2^w → ∃ k j, h (a+2^w*k) 0%2≠h (a+2^w*j) 0%2)
    (T : Nat) (period : ∀ t, T≤t → d nthPrime (t+2^w+1) 0=d nthPrime (t+1) 0) :
    ∀ t, T≤t → d nthPrime (t+1) 0=1 := by
  let q := d nthPrime (T+1) 0
  have fixed := period_constant ones w T mixed period
  have one : q=1 := by
    apply Classical.byContradiction
    intro ne
    have odd : q%2=1 := prime_left_odd (by omega)
    have big : 2≤q := by omega
    have div (j t : Nat) (ht : T≤t) : q ∣ h t j := by
      induction j generalizing t with
      | zero =>
        have next := prime_left_step t
        rw [fixed t ht,show t+2=(t+1)+1 by omega,fixed (t+1) (by omega)] at next
        change q=absDiff q (2*h t 0) at next
        unfold absDiff at next
        have e : h t 0=0 ∨ h t 0=q := by omega
        rcases e with e|e <;> simp [e]
      | succ j ih =>
        have left := ih t ht
        have parent := ih (t+1) (by omega)
        change q ∣ absDiff (h t j) (h t (j+1)) at parent
        by_cases le : h t j≤h t (j+1)
        · simp only [absDiff, Nat.sub_eq_zero_of_le le, Nat.zero_add] at parent
          exact Nat.sub_add_cancel le ▸ Nat.dvd_add parent left
        · have ge := Nat.le_of_not_ge le
          simp only [absDiff, Nat.sub_eq_zero_of_le ge, Nat.add_zero] at parent
          exact (Nat.dvd_sub_iff_right ge left).mp parent
    obtain ⟨m,w,seed,exitColor⟩ := exits q T big
    obtain ⟨j,_,miss⟩ := PrimeLandmarks.residue_change_forces_cell q T m w seed exitColor
    exact miss (div (m+j) T (Nat.le_refl T))
  intro t ht
  exact (fixed t ht).trans one

/-- Eight requires only the kernel-checked prime prefix through half-depth 38. -/
theorem period_eight_unit (ones : OneRuns) (exits : ClassExits) (T : Nat)
    (period : ∀ t, T≤t → d nthPrime (t+8+1) 0=d nthPrime (t+1) 0) :
    ∀ t, T≤t → d nthPrime (t+1) 0=1 :=
  dyadic_period_unit ones exits 3 eight_phase_witnesses T period

/-- A temporal period on one boundary is inherited by all translated columns. -/
private theorem period_columns (z : Nat → Nat) (T m : Nat)
    (per : ∀ t, T ≤ t → d z t 0 % 2 = d z (t+m) 0 % 2) :
    ∀ j t, T ≤ t → d z t j % 2 = d z (t+m) j % 2 := by
  intro j
  induction j with
  | zero => exact per
  | succ j ih =>
    intro t ht
    have here := ih t ht
    have next := ih (t+1) (by omega)
    rw [show t+1+m=t+m+1 by omega] at next
    change absDiff (d z t j) (d z t (j+1)) % 2 =
      absDiff (d z (t+m) j) (d z (t+m) (j+1)) % 2 at next
    rw [absDiff_bit, absDiff_bit, here] at next
    omega

/-- The coefficient of the last input is one at every depth. -/
private theorem right_bit (z : Nat → Nat) (r i : Nat)
    (ev : ∀ j, j < r → z (i+j) % 2 = 0) :
    d z r i % 2 = z (i+r) % 2 := by
  induction r generalizing i with
  | zero => simp [d]
  | succ r ih =>
    rw [d, absDiff_bit, even_cone z r i (fun j hj => ev j (by omega)),
      ih (i+1) (fun j hj => by
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using ev (j+1) (by omega))]
    rw [show i+1+r=i+(r+1) by omega]
    omega

/-- Long residue strings contain arbitrarily late strings even after sampling
at any fixed power-of-two stride. -/
private theorem sampled_run
    (runs : ∀ L C b, (b=1 ∨ b=3) → ∃ k, C ≤ k ∧
      ∀ j < L, nthPrime (k+j+1) % 4 = b)
    (w K C b : Nat) (hb : b=1 ∨ b=3) :
    ∃ s, C ≤ s ∧ ∀ j < K, primeColor (2^w*(s+j)) % 2 = b/2 := by
  let P := 2^w
  have pos : 0<P := Nat.pow_pos (by decide)
  obtain ⟨n,hn,word⟩ := runs (P*(K+1)) (P*C) b hb
  let s := n/P+1
  have div := Nat.mod_add_div n P
  have rem := Nat.mod_lt n pos
  have loc : n ≤ P*s ∧ P*s ≤ n+P := by
    dsimp [s]
    rw [Nat.mul_succ]
    omega
  have above : C ≤ s := by
    apply Nat.le_of_not_gt
    intro gt
    have lt := Nat.mul_lt_mul_of_pos_left gt pos
    omega
  refine ⟨s, above, ?_⟩
  intro j hj
  have bound := Nat.mul_le_mul_left P (show j+1 ≤ K by omega)
  rw [Nat.mul_succ] at bound
  have width := Nat.mul_succ P K
  have low : n ≤ P*(s+j) := by rw [Nat.mul_add]; omega
  have high : P*(s+j) < n+P*(K+1) := by rw [Nat.mul_add, width]; omega
  have color := word (P*(s+j)-n) (by omega)
  rw [Nat.add_sub_cancel' low] at color
  change (nthPrime (P*(s+j)+1)/2)%2=b/2
  rcases hb with rfl | rfl <;> omega

/-- Along the half-depths one less than a positive multiple of any power of two,
the canonical parity trace admits no eventual positive period. The displayed
prime-run hypothesis supplies the consecutive-prime input. -/
theorem mersenne_phase_no_eventual_period
    (runs : ∀ L C b, (b=1 ∨ b=3) → ∃ k, C ≤ k ∧
      ∀ j < L, nthPrime (k+j+1) % 4 = b)
    (w m N : Nat) (hm : 0 < m) :
    ∃ k, N ≤ k ∧
      h (2^w*(k+1)-1) 0 % 2 ≠ h (2^w*(k+m+1)-1) 0 % 2 := by
  let P := 2^w
  let z := fun j => primeColor (P*j)
  have pos : 0 < P := Nat.pow_pos (by decide)
  have grid (k : Nat) : h (P*(k+1)-1) 0 % 2 = d z (k+1) 0 % 2 := by
    have hp : 0 < P*(k+1) := Nat.mul_pos pos (by omega)
    rw [halfRow_color, show P*(k+1)-1+1=P*(k+1) by omega, bitRow_exact]
    simpa only [z, P, Nat.mul_zero, Nat.zero_add, d] using
      (stride primeColor w 0 (k+1) 0).symm
  apply Classical.byContradiction
  intro absent
  have per (t : Nat) (ht : N+1 ≤ t) :
      d z t 0 % 2 = d z (t+m) 0 % 2 := by
    have eq : h (P*((t-1)+1)-1) 0 % 2 =
        h (P*((t-1)+m+1)-1) 0 % 2 :=
      Classical.byContradiction (fun ne => absent ⟨t-1, by omega, ne⟩)
    have left := grid (t-1)
    have right := grid (t-1+m)
    rw [left, right, show t-1+1=t by omega, show t-1+m+1=t+m by omega] at eq
    omega
  have equal := period_columns z (N+1) m per
  let R := N+1+m
  obtain ⟨s,_,zeros⟩ := sampled_run runs w R 0 1 (Or.inl rfl)
  -- The equality of the two rows propagates this zero string forever:
  -- the first later one, if any, would be the sole right-end input of
  -- a depth-R cone whose depth-(N+1) prefix is all even.
  have forever (j : Nat) : z (s+j) % 2 = 0 := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      by_cases small : j < R
      · exact zeros j small
      · let i := s+(j-R)
        have ev (k : Nat) (hk : k < R) : z (i+k) % 2 = 0 := by
          simpa only [i, Nat.add_assoc] using ih (j-R+k) (by omega)
        have lo := even_cone z (N+1) i (fun k hk => ev k (by dsimp [R]; omega))
        have hi := right_bit z R i ev
        have e := equal i (N+1) (Nat.le_refl _)
        change d z (N+1) i % 2 = d z R i % 2 at e
        rw [lo,hi,show i+R=s+j by dsimp [i]; omega] at e
        exact e.symm
  obtain ⟨t,ht,one⟩ := sampled_run runs w 1 s 3 (Or.inr rfl)
  have hzero := forever (t-s)
  rw [Nat.add_sub_cancel' ht] at hzero
  have hone := one 0 (by decide)
  change z (t+0)%2=3/2 at hone
  rw [Nat.add_zero] at hone
  omega

private theorem strict_rise_bit (t : Nat)
    (rise : d nthPrime (t+1) 0 < d nthPrime (t+2) 0) :
    h t 0 % 2 = ((d nthPrime (t+2) 0 - d nthPrime (t+1) 0) % 4 / 2 + 1) % 2 := by
  have step := prime_left_step t
  have odd := prime_left_odd (k := t+1) (by omega)
  unfold absDiff at step
  omega

/-- On a Mersenne phase consisting entirely of late strict rises of the full
root, their sizes modulo four cannot have any eventual positive period. -/
theorem mersenne_rise_sizes
    (runs : ∀ L C b, (b=1 ∨ b=3) → ∃ k, C ≤ k ∧
      ∀ j < L, nthPrime (k+j+1) % 4 = b)
    (w m N : Nat) (hm : 0 < m) :
    let t := fun k => 2^w*(k+1)-1
    let L := fun s => d nthPrime (s+1) 0
    (∀ k, N ≤ k → L (t k) < L (t k+1)) →
    ∃ k, N ≤ k ∧ (L (t k+1) - L (t k)) % 4 ≠
      (L (t (k+m)+1) - L (t (k+m))) % 4 := by
  dsimp only
  intro rise
  obtain ⟨k, hk, differ⟩ := mersenne_phase_no_eventual_period runs w m N hm
  refine ⟨k, hk, ?_⟩
  intro same
  apply differ
  rw [strict_rise_bit _ (rise k hk), strict_rise_bit _ (rise (k+m) (by omega))]
  rw [same]

end Conjecture.PhaseRecurrence
