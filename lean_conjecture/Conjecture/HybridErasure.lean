import Conjecture.DyadicFirewall
import Conjecture.Edge
import Conjecture.ShallowPrimes

namespace Conjecture.HybridErasure

/-- Replace the first j entries of baseline b by their true values in a. -/
def hybrid (a b : Nat → Nat) (j i : Nat) : Nat :=
  if i<j then a i else b i

/-- Agreement on the possibly affected cells of one row suffices for full
row equality and therefore agreement at every later row. -/
theorem hybrid_erasure (a b : Nat → Nat) (j t : Nat)
    (affected : ∀ i, i≤j → j≤i+t →
      d (hybrid a b j) t i=d (hybrid a b (j+1)) t i) :
    ∀ s, t≤s → ∀ i, d (hybrid a b j) s i=d (hybrid a b (j+1)) s i := by
  have eq : d (hybrid a b j) t=d (hybrid a b (j+1)) t := by
    funext i
    by_cases hit : i≤j ∧ j≤i+t
    · exact affected i hit.1 hit.2
    · apply fixed_cone_value
      intro k lo hi
      by_cases before : k<j
      · simp [hybrid,before,show k<j+1 by omega]
      · simp [hybrid,before,show ¬ k<j+1 by omega]
  intro s hs i
  rw [show s=t+(s-t) by omega,d_restart,d_restart,eq]

/-- Deadline-limited single-site erasures transfer all binary roots of a
baseline to the canonical prime sequence. Only one erased row per site is
required, and the affected interval is exactly its possible dependency cone. -/
theorem gilbreath_of_hybrid_erasure (b : Nat → Nat)
    (roots : ∀ s, d b s 0≤1)
    (erase : ∀ j, ∃ t, t≤j ∧ ∀ i, i≤j → j≤i+t →
      d (hybrid h1 b j) t i=d (hybrid h1 b (j+1)) t i) :
    GilbreathConjecture := by
  apply gilbreath_iff_boundary.mpr
  intro s
  have chain (j : Nat) (hj : j≤s+1) : d (hybrid h1 b j) s 0=d b s 0 := by
    induction j with
    | zero => have eq : hybrid h1 b 0=b := by funext i; simp [hybrid]
              rw [eq]
    | succ j ih =>
      obtain ⟨t,ht,he⟩ := erase j
      rw [←hybrid_erasure h1 b j t he s (by omega) 0,ih (by omega)]
  have value : d (hybrid h1 b (s+1)) s 0=h s 0 := by
    apply fixed_cone_value
    intro j _ hi
    simp [hybrid,show j<s+1 by omega]
  rw [←value,chain (s+1) (by omega)]
  exact roots s

/-- If an entry is binary at time S and its right neighbor remains binary
from S onwards, then the entry also remains binary. -/
private theorem persistent_binary (a : Nat → Nat) (i S : Nat)
    (here : d a S i≤1) (neighbor : ∀ s, S≤s → d a s (i+1)≤1) :
    ∀ s, S≤s → d a s i≤1 := by
  have step (k : Nat) : d a (S+k) i≤1 := by
    induction k with
    | zero => simpa using here
    | succ k ih =>
      have b := neighbor (S+k) (by omega)
      change absDiff (d a (S+k) i) (d a (S+k) (i+1))≤1
      unfold absDiff
      omega
  intro s hs
  simpa only [show S+(s-S)=s by omega] using step (s-S)

/-- Once the right neighbor is binary, each odd encounter drains one unit
from a nonbinary left entry. A minimal attained value rules out perpetual
positive excess. -/
private theorem settle_left (a : Nat → Nat) (i S : Nat)
    (neighbor : ∀ s, S≤s → d a s (i+1)≤1)
    (odd : ∀ R, ∃ s, R≤s ∧ d a s (i+1)%2=1) :
    ∃ R, S≤R ∧ d a R i≤1 := by
  apply Classical.byContradiction
  intro never
  have big (t : Nat) (ht : S≤t) : 1<d a t i := by
    apply Classical.byContradiction
    intro low
    exact never ⟨t,ht,by omega⟩
  obtain ⟨m,⟨T,hT,val⟩,minval⟩ := least_nat_witness
    (P := fun x => ∃ t, S≤t ∧ d a t i=x) ⟨d a S i,S,by omega,rfl⟩
  have drain (t : Nat) (ht : S≤t) :
      d a (t+1) i+d a t (i+1)=d a t i := by
    have a1 := big t ht
    have b1 := neighbor t ht
    simp only [d,absDiff]
    omega
  have stay (k : Nat) : d a (T+k) i=m := by
    induction k with
    | zero => simpa using val
    | succ k ih =>
      have step := drain (T+k) (by omega)
      have lb := minval _ ⟨T+k+1,by omega,rfl⟩
      rw [←Nat.add_assoc]
      omega
  obtain ⟨U,hU,hu⟩ := odd T
  have old := stay (U-T)
  rw [show T+(U-T)=U by omega] at old
  have new := stay (U-T+1)
  rw [show T+(U-T+1)=U+1 by omega] at new
  have step := drain U (by omega)
  omega

/-- A permanently binary right neighbor with arbitrarily late odd values
forces the left column to become permanently binary. -/
theorem settle_from_neighbor (a : Nat → Nat) (i S : Nat)
    (neighbor : ∀ s, S≤s → d a s (i+1)≤1)
    (odd : ∀ R, ∃ s, R≤s ∧ d a s (i+1)%2=1) :
    ∃ R, S≤R ∧ ∀ s, R≤s → d a s i≤1 := by
  obtain ⟨R,hr,one⟩ := settle_left a i S neighbor odd
  exact ⟨R,hr,persistent_binary a i R one (fun s hs => neighbor s (by omega))⟩

/-- A binary tail and arbitrarily late odd values at every fixed column
imply that the entire difference row eventually becomes binary forever.
This is qualitative and does not furnish the deadline in the preceding theorem. -/
theorem eventually_binary_of_binary_tail (a : Nat → Nat) (N : Nat)
    (tail : ∀ i, N≤i → a i≤1)
    (odd : ∀ i S, ∃ s, S≤s ∧ d a s i%2=1) :
    ∃ S, ∀ s, S≤s → ∀ i, d a s i≤1 := by
  have tailRow : ∀ s i, N≤i → d a s i≤1 := by
    intro s i hi
    exact binary_cone a s i (fun j lo _ => tail j (by omega))
  have retreat (k : Nat) : ∃ S, ∀ s, S≤s → ∀ i, N-k≤i → d a s i≤1 := by
    induction k with
    | zero => exact ⟨0,fun s _ i hi => tailRow s i (by omega)⟩
    | succ k ih =>
      obtain ⟨S,good⟩ := ih
      let i := N-(k+1)
      have neighbor : ∀ s, S≤s → d a s (i+1)≤1 := by
        intro s hs
        exact good s hs (i+1) (by dsimp [i]; omega)
      obtain ⟨R,hr,stable⟩ := settle_from_neighbor a i S neighbor (odd (i+1))
      refine ⟨R,fun s hs j hj => ?_⟩
      by_cases e : j=i
      · rw [e]; exact stable s hs
      · exact good s (by omega) j (by dsimp [i] at e; omega)
  obtain ⟨S,good⟩ := retreat N
  exact ⟨S,fun s hs i => good s hs i (by omega)⟩

/-- Pointwise parity equality persists through every row. -/
theorem parity_persistence (a b : Nat → Nat)
    (same : ∀ i, a i%2=b i%2) (s i : Nat) :
    d a s i%2=d b s i%2 := by
  induction s generalizing i with
  | zero => exact same i
  | succ s ih =>
    change absDiff (d a s i) (d a s (i+1))%2=
      absDiff (d b s i) (d b s (i+1))%2
    rw [absDiff_bit,absDiff_bit,ih i,ih (i+1)]

/-- For a pointwise binary parity baseline, sufficiently late rows of any
finite-prefix hybrid agree with the baseline provided all hybrid columns
are odd arbitrarily late. No quantitative deadline follows. -/
theorem eventual_hybrid_erasure (a b : Nat → Nat) (j : Nat)
    (binary : ∀ i, b i≤1) (same : ∀ i, a i%2=b i%2)
    (odd : ∀ i S, ∃ s, S≤s ∧ d (hybrid a b j) s i%2=1) :
    ∃ S, ∀ s, S≤s → ∀ i, d (hybrid a b j) s i=d b s i := by
  obtain ⟨S,good⟩ := eventually_binary_of_binary_tail (hybrid a b j) j
    (fun i hi => by simpa [hybrid,show ¬ i<j by omega] using binary i) odd
  have bits : ∀ i, hybrid a b j i%2=b i%2 := by
    intro i
    by_cases e : i<j
    · simpa [hybrid,e] using same i
    · simp [hybrid,e]
  refine ⟨S,fun s hs i => ?_⟩
  have p := parity_persistence (hybrid a b j) b bits s i
  have x := good s hs i
  have y := binary_cone b s i (fun k _ _ => binary k)
  omega

/-- Conditional on arbitrarily far monochromatic mod-four prime runs of
both odd classes, no canonical half-gap column is permanently even. -/
theorem prime_temporal_odd_of_runs
    (runs : ∀ L C b, (b=1 ∨ b=3) → ∃ k, C≤k ∧
      ∀ j<L, nthPrime (k+j+1)%4=b) :
    ∀ i S, ∃ s, S≤s ∧ h s i%2=1 := by
  intro i S
  apply Classical.byContradiction
  intro never
  have horiz (k t : Nat) : h (S+t) (i+k)%2=0 := by
    induction k generalizing t with
    | zero =>
      have bad : h (S+t) (i+0)%2≠1 := fun he => never ⟨S+t,by omega,by simpa using he⟩
      omega
    | succ k ih =>
      have a := ih t
      have b := ih (t+1)
      change absDiff (h (S+t) (i+k)) (h (S+t) (i+k+1))%2=0 at b
      rw [absDiff_bit,a] at b
      rw [show i+(k+1)=i+k+1 by omega]
      omega
  let D := 2^(S+1)
  have pos : 0<D := Nat.pow_pos (by decide)
  have per (u : Nat) (hu : i≤u) : nthPrime (u+1)%4=nthPrime (u+D+1)%4 := by
    apply ShallowPrimes.even_block_prime_period S u (S+1)
    · exact Nat.le_of_lt Nat.lt_two_pow_self
    · intro j _
      have z := horiz (u+j-i) 0
      rw [show i+(u+j-i)=u+j by omega,Nat.add_zero] at z
      exact z
  obtain ⟨k,hk,ones⟩ := runs D i 1 (Or.inl rfl)
  have forever (j : Nat) : nthPrime (k+j+1)%4=1 := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      by_cases short : j<D
      · exact ones j short
      · have step := per (k+(j-D)) (by omega)
        rw [show k+(j-D)+D=k+j by omega] at step
        exact step.symm.trans (ih (j-D) (by omega))
  obtain ⟨p,after,three⟩ := runs 1 k 3 (Or.inr rfl)
  have one := forever (p-k)
  rw [Nat.add_sub_cancel' after] at one
  have neq := three 0 (by decide)
  simp only [Nat.add_zero] at neq
  omega

/-- Every finite prefix replaced by its genuine half-gaps eventually erases
against the genuine raw parity tail, conditional on the mod-four prime run
property. This gives finite settling times, not the needed deadlines. -/
theorem prime_hybrid_eventual_erasure
    (runs : ∀ L C b, (b=1 ∨ b=3) → ∃ k, C≤k ∧
      ∀ j<L, nthPrime (k+j+1)%4=b) (j : Nat) :
    ∃ S, ∀ s, S≤s → ∀ i,
      d (hybrid h1 (fun k => h1 k%2) j) s i=d (fun k => h1 k%2) s i := by
  apply eventual_hybrid_erasure h1 (fun k => h1 k%2) j
  · intro i; omega
  · intro i; omega
  · intro i S
    obtain ⟨s,hs,odd⟩ := prime_temporal_odd_of_runs runs i S
    have bits (k : Nat) : hybrid h1 (fun k => h1 k%2) j k%2=h1 k%2 := by
      by_cases e : k<j <;> simp [hybrid,e]
    exact ⟨s,hs,(parity_persistence _ _ bits s i).trans odd⟩

end Conjecture.HybridErasure
