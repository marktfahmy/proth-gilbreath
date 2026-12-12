import Conjecture.ShallowPrimes

namespace Conjecture.StripWall

/-- A multiple wall next to a narrow two-column strip can only support
an initial maximal-height plateau, followed by a permanent unit phase.
No a priori upper bound on the wall is needed. -/
theorem strip_switch (x y w : Nat → Nat) (T B M : Nat)
    (bpos : 2≤B) (large : 2*B+1≤M)
    (ycap : ∀ t≤T, y t≤2*B) (xcap : ∀ t≤T, x t≤B)
    (wall : ∀ t<T, M∣w t)
    (ystep : ∀ t<T, y (t+1)=absDiff (y t) (w t))
    (xstep : ∀ t<T, x (t+1)=absDiff (x t) (y t))
    (unit : y T=1) :
    ∃ k, k≤T ∧ (∀ t<k, y t=2*B) ∧
      (∀ t, k≤t → t≤T → y t=1) ∧
      (∀ t, k≤t → t<T → w t=0) := by
  have wall_cases (t : Nat) (ht : t<T) : w t=0 ∨ w t=M := by
    have step := ystep t ht
    have yc := ycap t (by omega)
    have yn := ycap (t+1) (by omega)
    unfold absDiff at step
    have wb : w t≤4*B := by omega
    obtain ⟨q,hq⟩ := wall t ht
    by_cases qz : q=0
    · exact Or.inl (by simp [hq,qz])
    by_cases qo : q=1
    · exact Or.inr (by simp [hq,qo])
    have ge := Nat.mul_le_mul_left M (show 2≤q by omega)
    rw [Nat.mul_comm M 2,← hq] at ge
    omega
  have form_strong (t : Nat) (ht : t≤T) : y t=1 ∨ (y t=2*B ∧ M=2*B+1) := by
    have go (n : Nat) (hn : n≤T) : y (T-n)=1 ∨ (y (T-n)=2*B ∧ M=2*B+1) := by
      induction n with
      | zero => simpa using Or.inl unit
      | succ n ih =>
        let t := T-(n+1)
        have eq : t+1=T-n := by dsimp [t]; omega
        have old := ih (by omega)
        rw [←eq] at old
        have ts : t<T := by dsimp [t]; omega
        have st := ystep t ts
        have yc := ycap t (by omega)
        have yn := ycap (t+1) (by omega)
        change y t=1 ∨ (y t=2*B ∧ M=2*B+1)
        rcases wall_cases t ts with wz|wm
        · rw [wz] at st
          unfold absDiff at st
          rcases old with one|⟨high,shape⟩ <;> omega
        · rw [wm] at st
          unfold absDiff at st
          rcases old with one|⟨high,shape⟩ <;> omega
    simpa only [Nat.sub_sub_self ht] using go (T-t) (by omega)
  have form (t : Nat) (ht : t≤T) : y t=1 ∨ y t=2*B := by
    rcases form_strong t ht with one|⟨high,_⟩
    · exact Or.inl one
    · exact Or.inr high
  have stable (t : Nat) (ht : t<T) (one : y t=1) : y (t+1)=1 := by
    rcases form (t+1) (by omega) with eq|eq
    · exact eq
    · have more : t+1<T := by
        by_cases endp : t+1=T
        · rw [endp,unit] at eq
          omega
        · omega
      have xc := xcap t (by omega)
      have xn := xcap (t+1) (by omega)
      have xnn := xcap (t+1+1) (by omega)
      have st := xstep t ht
      have nxt := xstep (t+1) more
      rw [one] at st
      rw [eq] at nxt
      unfold absDiff at st nxt
      omega
  obtain ⟨k,⟨kt,ko⟩,least⟩ := least_nat_witness
    (P := fun t => t≤T ∧ y t=1) ⟨T,by omega,unit⟩
  have after (t : Nat) (lo : k≤t) (hi : t≤T) : y t=1 := by
    have go (n : Nat) (hn : k+n≤T) : y (k+n)=1 := by
      induction n with
      | zero => simpa using ko
      | succ n ih =>
        rw [show k+(n+1)=k+n+1 by omega]
        exact stable _ (by omega) (ih (by omega))
    simpa only [Nat.add_sub_cancel' lo] using go (t-k) (by omega)
  refine ⟨k,kt,?_,after,?_⟩
  · intro t ht
    rcases form t (by omega) with one|high
    · have := least t ⟨by omega,one⟩
      omega
    · exact high
  · intro t lo hi
    have one := after t lo (by omega)
    have next := after (t+1) (by omega) (by omega)
    have step := ystep t hi
    rw [one,next] at step
    rcases wall_cases t hi with wz|wm
    · exact wz
    · rw [wm] at step
      unfold absDiff at step
      omega

/-- Canonical triangle specialization, with time beginning at arbitrary
row r and y in column c+1 (x is column c, and wall is column c+2). -/
theorem triangle_strip_switch (a : Nat → Nat) (r c T B M : Nat)
    (bpos : 2≤B) (large : 2*B+1≤M)
    (ycap : ∀ t≤T, d a (r+t) (c+1)≤2*B)
    (xcap : ∀ t≤T, d a (r+t) c≤B)
    (wall : ∀ t<T, M∣d a (r+t) (c+2))
    (unit : d a (r+T) (c+1)=1) :
    ∃ k, k≤T ∧ (∀ t<k, d a (r+t) (c+1)=2*B) ∧
      (∀ t, k≤t → t≤T → d a (r+t) (c+1)=1) ∧
      (∀ t, k≤t → t<T → d a (r+t) (c+2)=0) := by
  apply strip_switch (fun t => d a (r+t) c) (fun t => d a (r+t) (c+1))
    (fun t => d a (r+t) (c+2)) T B M bpos large ycap xcap wall _ _ unit
  · intro t _
    change d a (r+(t+1)) (c+1)=absDiff (d a (r+t) (c+1)) (d a (r+t) (c+2))
    rw [show r+(t+1)=r+t+1 by omega]
    rfl
  · intro t _
    change d a (r+(t+1)) c=absDiff (d a (r+t) c) (d a (r+t) (c+1))
    rw [show r+(t+1)=r+t+1 by omega]
    rfl


/-- The switch, if present, is also the only nonzero wall step. At that
step the modulus must be exactly the smallest allowed modulus. -/
theorem strip_single_pulse (x y w : Nat → Nat) (T B M : Nat)
    (bpos : 2≤B) (large : 2*B+1≤M)
    (ycap : ∀ t≤T, y t≤2*B) (xcap : ∀ t≤T, x t≤B)
    (wall : ∀ t<T, M∣w t)
    (ystep : ∀ t<T, y (t+1)=absDiff (y t) (w t))
    (xstep : ∀ t<T, x (t+1)=absDiff (x t) (y t))
    (unit : y T=1) :
    ∃ k, k≤T ∧ (∀ t<k, y t=2*B) ∧
      (∀ t, k≤t → t≤T → y t=1) ∧
      (0<k → M=2*B+1) ∧
      (∀ t<T, w t = if t+1=k then 2*B+1 else 0) ∧
      (∀ t, 0<k → t≤k → x t=B) := by
  obtain ⟨k,kt,before,after,zero⟩ := strip_switch x y w T B M bpos large ycap xcap wall ystep xstep unit
  have jump (hk : 0<k) : w (k-1)=2*B+1 ∧ M=2*B+1 := by
    have step := ystep (k-1) (by omega)
    rw [show k-1+1=k by omega,after k (by omega) kt,before _ (by omega)] at step
    have dv := wall (k-1) (by omega)
    unfold absDiff at step
    have pos : 0<w (k-1) := by omega
    have low := Nat.le_of_dvd pos dv
    omega
  refine ⟨k,kt,before,after,fun hk => (jump hk).2,?_,?_⟩
  · intro t ht
    by_cases sw : t+1=k
    · rw [ite_eq_left sw]
      have eq : t=k-1 := by omega
      rw [eq]
      exact (jump (by omega)).1
    · rw [ite_eq_right sw]
      by_cases late : k≤t
      · exact zero t late ht
      · have m := (jump (by omega)).2
        have st := ystep t ht
        rw [before t (by omega),before (t+1) (by omega)] at st
        unfold absDiff at st
        by_cases wz : w t=0
        · exact wz
        · have val : w t=4*B := by omega
          obtain ⟨q,hq⟩ := wall t ht
          by_cases qz : q=0
          · simp [qz] at hq; omega
          by_cases qo : q=1
          · simp [qo] at hq; omega
          have low := Nat.mul_le_mul_left M (show 2≤q by omega)
          rw [Nat.mul_comm M 2,←hq] at low
          omega
  · intro t hk ht
    by_cases earlier : t<k
    · have xs := xstep t (by omega)
      rw [before t earlier] at xs
      have a := xcap t (by omega)
      have b := xcap (t+1) (by omega)
      unfold absDiff at xs
      omega
    · have eq : t=k := by omega
      rw [eq]
      have xs := xstep (k-1) (by omega)
      rw [show k-1+1=k by omega,before _ (by omega)] at xs
      have a := xcap (k-1) (by omega)
      have b := xcap k kt
      unfold absDiff at xs
      omega

/-- A dyadic shift compares the indexed prime colors across an odd
horizontal block. It reverses the bit when b+1 is the dyadic depth
itself and copies the bit at any strictly larger dyadic depth. -/
theorem odd_block_prime_colors (b m i : Nat) (depth : b+1≤2^m)
    (odd : ∀ k, k≤2^m-(b+1) → h b (i+k)%2=1) :
    (primeColor i%2 + primeColor (i+2^m)%2)%2 = if b+1=2^m then 1 else 0 := by
  by_cases same : b+1=2^m
  · rw [ite_eq_left same,←mersenne_halfRow_bit,show 2^m-1=b by omega]
    simpa using odd 0 (by omega)
  · rw [ite_eq_right same]
    have equal := ShallowPrimes.even_block_prime_period (b+1) i m (by omega) (by
      intro k hk
      change absDiff (h b (i+k)) (h b (i+k+1))%2=0
      rw [absDiff_bit,odd k (by omega),show i+k+1=i+(k+1) by omega,odd (k+1) (by omega)])
    unfold primeColor
    omega

end Conjecture.StripWall
