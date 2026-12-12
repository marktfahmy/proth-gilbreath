import Conjecture.Extremal
import Conjecture.SourceResidueLoss
import Conjecture.RecordLoss

namespace Conjecture.FiveWall

/-- Positive scores certify states that can reach a terminal prefix of four
ones. While the wall supplies only zero or five, each five spends a point. -/
private def score : Nat → Nat → Nat → Nat → Nat
  | 0,0,0,1 | 0,0,1,1 | 0,1,0,1 | 0,1,2,1 | 1,1,1,1 => 4
  | 0,0,1,4 => 3
  | 0,1,2,4 | 1,1,2,4 | 1,2,3,4 => 5
  | 0,1,3,1 => 2
  | 0,1,3,6 | 1,0,2,6 | 1,2,0,4 | 1,2,4,4 => 7
  | 1,0,2,4 | 1,2,2,4 | 1,2,4,6 => 1
  | 1,2,3,1 | 1,2,4,1 => 6
  | _,_,_,_ => 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem score_step : ∀ (x : Fin 2) (y : Fin 3) (z : Fin 5) (b : Fin 9)
    (k : Fin 4),
    let current := score x y z b
    let after := score (absDiff x y) (absDiff y z) (absDiff z b) (absDiff b (5*k.val))
    current≤7 ∧ (0<after → 0<current ∧ (k.val≤1 →
      after+(if k.val=1 then 1 else 0)≤current)) := by decide

/-- Count odd wall inputs at steps 0 through len-1. -/
def oddVisits (wall : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => oddVisits wall n + (if wall n%2=1 then 1 else 0)

/-- On any subinterval of a strip ending in four ones, at most six fives
can occur while all wall inputs are at most five. -/
theorem six_odd_visits (a : Nat → Nat) (T u len : Nat) (fit : u+len≤T)
    (caps : ∀ t≤T, ∀ i<4, d a t i≤2^i)
    (wall : ∀ t<T, 5∣d a t 4)
    (finish : ∀ i<4, d a T i=1)
    (low : ∀ k<len, d a (u+k) 4≤5) :
    oddVisits (fun k => d a (u+k) 4) len≤6 := by
  let sc (t : Nat) := score (d a t 0) (d a t 1) (d a t 2) (d a t 3)
  have step (t : Nat) (ht : t<T) :
      sc t≤7 ∧ (0<sc (t+1) → 0<sc t ∧ (d a t 4≤5 →
        sc (t+1)+(if d a t 4%2=1 then 1 else 0)≤sc t)) := by
    have h0 := caps t (by omega) 0 (by decide)
    have h1 := caps t (by omega) 1 (by decide)
    have h2 := caps t (by omega) 2 (by decide)
    have h3 := caps t (by omega) 3 (by decide)
    have hn := caps (t+1) (by omega) 3 (by decide)
    change absDiff (d a t 3) (d a t 4)≤8 at hn
    unfold absDiff at hn
    obtain ⟨k,hk⟩ := wall t ht
    have klt : k<4 := by change d a t 3≤8 at h3; omega
    have cert := score_step ⟨d a t 0,by change d a t 0≤1 at h0; omega⟩
      ⟨d a t 1,by change d a t 1≤2 at h1; omega⟩
      ⟨d a t 2,by change d a t 2≤4 at h2; omega⟩
      ⟨d a t 3,by change d a t 3≤8 at h3; omega⟩ ⟨k,klt⟩
    dsimp only at cert
    rw [←hk] at cert
    change sc t≤7 ∧ (0<sc (t+1) → 0<sc t ∧ (k≤1 →
      sc (t+1)+(if k=1 then 1 else 0)≤sc t)) at cert
    refine ⟨cert.1,fun pos => ⟨(cert.2 pos).1, fun small => ?_⟩⟩
    have cost := (cert.2 pos).2 (by omega)
    simpa only [show (d a t 4%2=1) ↔ k=1 by omega] using cost
  have terminal : 0<sc T := by
    dsimp only [sc]
    rw [finish 0 (by decide),finish 1 (by decide),finish 2 (by decide),finish 3 (by decide)]
    decide
  have pos (t : Nat) (ht : t≤T) : 0<sc t := by
    have back (n : Nat) (hn : n≤T) : 0<sc (T-n) := by
      induction n with
      | zero => simpa using terminal
      | succ n ih =>
        apply ((step _ (show T-(n+1)<T by omega)).2 _).1
        rw [show T-(n+1)+1=T-n by omega]
        exact ih (by omega)
    simpa only [Nat.sub_sub_self ht] using back (T-t) (by omega)
  have running (n : Nat) (hn : n≤len) :
      oddVisits (fun k => d a (u+k) 4) n+sc (u+n)≤sc u := by
    induction n with
    | zero => simp [oddVisits]
    | succ n ih =>
      have prev := ih (by omega)
      have cost := ((step (u+n) (by omega)).2 (pos _ (by omega))).2 (low n (by omega))
      change oddVisits (fun k => d a (u+k) 4) n+
        (if d a (u+n) 4%2=1 then 1 else 0)+sc (u+n+1)≤sc u
      omega
  by_cases empty : len=0
  · simp [empty,oddVisits]
  · have upper := (step u (by omega)).1
    have lower := pos (u+len) fit
    have sum := running len (Nat.le_refl _)
    omega

/-- Seven odd visits starting with an odd wall entry force a multiple of five of size at
least fifteen in the raw domain of those visits. -/
theorem fifteen_in_base (a : Nat → Nat) (T u len : Nat) (fit : u+len≤T)
    (caps : ∀ t≤T, ∀ i<4, d a t i≤2^i)
    (base : ∀ j≤T, 5∣a (4+j))
    (finish : ∀ i<4, d a T i=1)
    (hit : d a u 4%2=1) (many : 7≤oddVisits (fun k => d a (u+k) 4) len) :
    ∃ j≤u+len, 15≤a (4+j) := by
  apply Classical.byContradiction
  intro no
  have bounded (j : Nat) (hj : j≤u+len) : a (4+j)≤10 := by
    have lt : a (4+j)<15 := by
      apply Nat.lt_of_not_ge
      exact fun h => no ⟨j,hj,h⟩
    obtain ⟨k,hk⟩ := base j (by omega)
    omega
  have wall (t : Nat) (ht : t<T) : 5∣d a t 4 := by
    refine ⟨d (fun j => a j/5) t 4,scaled_cone _ _ _ _ _ ?_⟩
    intro j jl jr
    have dv := base (j-4) (by omega)
    rw [show 4+(j-4)=j by omega] at dv
    exact (Nat.mul_div_cancel' dv).symm
  have low (k : Nat) (hk : k<len) : d a (u+k) 4≤5 := by
    have cap (i : Nat) (hl : 4≤i) (hr : i≤4+k) : d a u i≤10 := by
      apply cone_cap
      intro j jl jr
      have := bounded (j-4) (by omega)
      simpa only [Nat.add_sub_of_le (show 4≤j by omega)] using this
    have capAtHit := cap 4 (by omega) (by omega)
    have reduced := interior_marker (d a u) k 4 10 cap
      ⟨4,Nat.le_refl _,by omega,by omega,by omega⟩
    rw [←d_restart] at reduced
    obtain ⟨m,hm⟩ := wall (u+k) (by omega)
    omega
  have count := six_odd_visits a T u len fit caps wall finish low
  omega

/-- A peak after W rows either has a base entry at least twenty or is a
genuine extremum on a block of W+1 zeros and fifteens. Its selected
parent at the base then has the same amplitude as the peak. -/
theorem twenty_or_fifteen_block (a : Nat → Nat) (W T u len : Nat)
    (fit : u+len≤T)
    (caps : ∀ t≤W+T, ∀ i<4, d a t i≤2^i)
    (base : ∀ j≤W+T, 5∣a (4+j))
    (finish : ∀ i<4, d a (W+T) i=1)
    (hit : d a (W+u) 4%2=1)
    (many : 7≤oddVisits (fun k => d a (W+(u+k)) 4) len) :
    (∃ j≤W+u+len, 20≤a (4+j)) ∨
    ∃ i≤u+len, d a W (4+i)=15 ∧
      a (GreedyFootprint.leaf a W (4+i))=15 ∧
      (∀ k≤W, a (4+i+k)=0 ∨ a (4+i+k)=15) ∧
      weightedWindow (pascalWeights W) (topIndicator 15 a) (4+i)%2=1 := by
  by_cases high : ∃ j≤W+u+len, 20≤a (4+j)
  · exact Or.inl high
  right
  have grid (j : Nat) (hj : j≤T) : 5∣d a W (4+j) := by
    refine ⟨d (fun k => a k/5) W (4+j),scaled_cone _ _ _ _ _ ?_⟩
    intro k hl hr
    have dv := base (k-4) (by omega)
    rw [show 4+(k-4)=k by omega] at dv
    exact (Nat.mul_div_cancel' dv).symm
  obtain ⟨i,hi,large⟩ := fifteen_in_base (d a W) T u len fit
    (fun t ht k hk => by rw [←d_restart]; exact caps _ (by omega) k hk)
    grid (by simpa only [d_restart a W T] using finish)
    (by simpa only [d_restart a W u] using hit)
    (by simpa only [d_restart a W] using many)
  have cap (k : Nat) (hl : 4+i≤k) (hr : k≤4+i+W) : a k≤15 := by
    have fitk : k-4≤W+u+len := by omega
    have lt : a (4+(k-4))<20 := Nat.lt_of_not_ge (fun h => high ⟨_,fitk,h⟩)
    obtain ⟨q,hq⟩ := base (k-4) (by omega)
    rw [show 4+(k-4)=k by omega] at lt hq
    omega
  have peak : d a W (4+i)=15 := Nat.le_antisymm (cone_cap _ _ _ _ cap) large
  have ⟨ends,parity⟩ := (extremal_iff a W (4+i) 15 (by decide) cap).mp peak
  have ⟨lo,hiLeaf,val⟩ := GreedyFootprint.leaf_bounds a W (4+i)
  refine ⟨i,hi,peak,Nat.le_antisymm (cap _ lo hiLeaf) (Nat.le_trans large val),?_,parity⟩
  exact fun k hk => ends _ (by omega) (by omega)

/-- A positive amplitude can survive losslessly only if its first merge
on the actual path pairs it with zero. The location is the same
row-one parent selected by the rest of the path. -/
theorem lossless_first_pair (a : Nat → Nat) (s i : Nat)
    (retained : a (GreedyFootprint.leaf a (1+s) i)=d a (1+s) i) :
    let k := GreedyFootprint.leaf (d a 1) s i
    let v := d a (1+s) i
    i≤k ∧ k≤i+s ∧ ((a k=v ∧ a (k+1)=0) ∨ (a k=0 ∧ a (k+1)=v)) := by
  let k := GreedyFootprint.leaf (d a 1) s i
  have ⟨lo,hi,val⟩ := GreedyFootprint.leaf_bounds (d a 1) s i
  rw [←d_restart] at val
  change d a (1+s) i≤absDiff (a k) (a (k+1)) at val
  rw [GreedyFootprint.leaf_restart] at retained
  change a (if a (k+1)≤a k then k else k+1)=d a (1+s) i at retained
  refine ⟨lo,hi,?_⟩
  change (a k=_ ∧ a (k+1)=0) ∨ (a k=0 ∧ a (k+1)=_)
  unfold absDiff at val
  split at retained <;> omega

/-- A path of positive amplitude at most v bounds every cell between it and
column c after one strip width per unit of initial excess. Only the initial
entries on this side of the path enter the bound. -/
theorem moving_path_cap (a p : Nat → Nat) (T c v K : Nat)
    (step : ∀ t<T, p (t+1)≤p t ∧ p t≤p (t+1)+1)
    (value : ∀ t≤T, 0<d a t (p t) ∧ d a t (p t)≤v)
    (initial : ∀ i, c≤i → i≤p 0 → a i≤v+K) :
    ∀ t≤T, K*(p 0-c+1)≤t → ∀ i, c≤i → i≤p t → d a t i≤v := by
  let width := p 0-c+1
  have left (t : Nat) (ht : t≤T) : p t≤p 0 := by
    induction t with
    | zero => exact Nat.le_refl _
    | succ t ih => exact Nat.le_trans (step t (by omega)).1 (ih (by omega))
  have layers (m : Nat) (hm : m≤K) :
      ∀ t≤T, m*width≤t → ∀ i, c≤i → i≤p t → d a t i≤v+K-m := by
    induction m with
    | zero =>
      intro t ht _ i lo hi
      induction t generalizing i with
      | zero => exact initial i lo hi
      | succ t ih =>
        by_cases edge : i=p (t+1)
        · rw [edge]; have bound := (value _ ht).2; omega
        · have next := (step t (by omega)).1
          have x := ih (by omega) (by simp) i lo (by omega)
          have y := ih (by omega) (by simp) (i+1) (by omega) (by omega)
          change absDiff (d a t i) (d a t (i+1))≤_
          unfold absDiff
          omega
    | succ m ih =>
      intro t ht elapsed i lo hi
      let r := m*width
      have time : r+width≤t := by simpa only [Nat.succ_mul] using elapsed
      have crosses : ∃ k, r≤k ∧ k≤t ∧ i+(t-k)≤p k := ⟨t,by omega,by omega,by simpa using hi⟩
      obtain ⟨k,⟨start,stop,near⟩,first⟩ := least_nat_witness crosses
      have hit : i+(t-k)=p k := by
        by_cases atStart : k=r
        · have bound := left k (by omega)
          dsimp [width] at time
          omega
        · have before : ¬ i+(t-(k-1))≤p (k-1) := by
            intro h
            have := first (k-1) ⟨by omega,by omega,h⟩
            omega
          have motion := (step (k-1) (by omega)).1
          rw [show k-1+1=k by omega] at motion
          omega
      have cap := ih (by omega) k (by omega) start
      obtain ⟨positive,bounded⟩ := value k (by omega)
      have lower := interior_marker (d a k) (t-k) i (v+K-m)
        (fun j jl jr => cap j (by omega) (by omega))
        ⟨p k,by omega,by omega,by omega,by omega⟩
      rw [←d_restart,show k+(t-k)=t by omega] at lower
      omega
  simpa only [Nat.add_sub_cancel] using layers K (Nat.le_refl K)

/-- On a lossless larger-parent path the moving boundary is determined by
the given apex, including all tie choices. -/
theorem lossless_wall_settles (a : Nat → Nat) (T c v K : Nat) (pos : 0<v)
    (tip : d a T c=v) (retained : a (GreedyFootprint.leaf a T c)=v)
    (initial : ∀ i, c≤i → i≤GreedyFootprint.leaf a T c → a i≤v+K) :
    ∀ t≤T, K*(GreedyFootprint.leaf a T c-c+1)≤t → d a t c≤v := by
  let p (t : Nat) := GreedyFootprint.leaf (d a t) (T-t) c
  have start : p 0=GreedyFootprint.leaf a T c := by simp [p,d]
  have value (t : Nat) (ht : t≤T) : d a t (p t)=v := by
    have decomp : t+(T-t)=T := by omega
    have lower := (GreedyFootprint.leaf_bounds (d a t) (T-t) c).2.2
    rw [←d_restart,decomp,tip] at lower
    have upper := (GreedyFootprint.leaf_bounds a t (p t)).2.2
    have orig : GreedyFootprint.leaf a t (p t)=GreedyFootprint.leaf a T c := by
      rw [←decomp,GreedyFootprint.leaf_restart a t (T-t) c]
    rw [orig,retained] at upper
    exact Nat.le_antisymm upper lower
  have step (t : Nat) (ht : t<T) : p (t+1)≤p t ∧ p t≤p (t+1)+1 := by
    have decomp : T-t=1+(T-(t+1)) := by omega
    have one : d (d a t) 1=d a (t+1) := funext fun k => (d_restart a t 1 k).symm
    have eq : p t=GreedyFootprint.leaf (d a t) 1 (p (t+1)) := by
      dsimp only [p]
      rw [decomp,GreedyFootprint.leaf_restart,one]
    rw [eq]
    exact ⟨(GreedyFootprint.leaf_bounds _ 1 _).1,(GreedyFootprint.leaf_bounds _ 1 _).2.1⟩
  have result := moving_path_cap a p T c v K step
    (fun t ht => by rw [value t ht]; exact ⟨pos,Nat.le_refl _⟩) (by rwa [start])
  intro t ht enough
  exact result t ht (by rwa [start]) c (Nat.le_refl _) (GreedyFootprint.leaf_bounds _ _ _).1

/-- Seven odd visits force an amplitude budget on the side of the wall
ending at its actual source. Entries farther right may be arbitrarily large. -/
theorem five_wall_source_budget (a : Nat → Nat) (T u len K : Nat) (fit : u+len≤T)
    (caps : ∀ t≤T, ∀ i<4, d a t i≤2^i)
    (wall : ∀ t<T, 5∣d a t 4) (finish : ∀ i<4, d a T i=1)
    (tip : d a T 4=5) (retained : a (GreedyFootprint.leaf a T 4)=5)
    (initial : ∀ i, 4≤i → i≤GreedyFootprint.leaf a T 4 → a i≤5+K)
    (visits : 7≤oddVisits (fun k => d a (u+k) 4) len) :
    u<K*(GreedyFootprint.leaf a T 4-4+1) := by
  apply Nat.lt_of_not_ge
  intro enough
  have quiet := lossless_wall_settles a T 4 5 K (by decide) tip retained initial
  have few := six_odd_visits a T u len fit caps wall finish
    (fun k hk => quiet (u+k) (by omega) (by omega))
  omega

/-- Canonical specialization at two cuts of the same greedy path. The raw
source bounds the raw indices of every cell on its side of the wall. -/
theorem prime_five_wall_source_budget (S A T u len K : Nat) (endCut : A+T≤S)
    (fit : u+len≤T) (caps : ∀ t≤T, ∀ i<4, h (A+t) i≤2^i)
    (finish : ∀ i<4, h (A+T) i=1) (tip : h (A+T) 4=5)
    (column : RecordLoss.pathColumn h1 S (A+T)=4)
    (retained : h A (RecordLoss.pathColumn h1 S A)=5)
    (initial : ∀ i, 4≤i → i≤RecordLoss.pathColumn h1 S A → h A i≤5+K)
    (visits : 7≤oddVisits (fun k => h (A+(u+k)) 4) len) :
    u<K*(RecordLoss.pathColumn h1 S A-4+1) ∧
      RecordLoss.pathColumn h1 S A≤GreedyFootprint.leaf h1 S 0 ∧
      ∀ i≤RecordLoss.pathColumn h1 S A, GreedyFootprint.leaf h1 A i≤GreedyFootprint.leaf h1 S 0 := by
  let a := d h1 A
  have restart (t i : Nat) : d a t i=h (A+t) i := (d_restart h1 A t i).symm
  have path := RecordLoss.path_restart h1 S A (A+T) (by omega) endCut
  rw [column,show A+T-A=T by omega] at path
  change RecordLoss.pathColumn h1 S A=GreedyFootprint.leaf a T 4 at path
  have keep : a (GreedyFootprint.leaf a T 4)=5 := by rw [←path]; exact retained
  have peak : d a T 4=5 := (restart T 4).trans tip
  have grid := GreedyFootprint.lossless_divides a T 4 (keep.trans peak.symm)
  rw [peak] at grid
  have wall (t : Nat) (ht : t<T) : 5∣d a t 4 := by
    refine ⟨d (fun k => a k/5) t 4,scaled_cone _ _ _ _ _ ?_⟩
    intro j jl jr
    exact (Nat.mul_div_cancel' (grid j jl (by omega))).symm
  constructor
  · rw [path]
    exact five_wall_source_budget a T u len K fit
      (fun t ht i hi => (restart t i) ▸ caps t ht i hi)
      wall (fun i hi => (restart T i).trans (finish i hi)) peak keep
      (fun i lo hi => initial i lo (path ▸ hi)) (by simpa only [restart] using visits)
  · have raw := RecordLoss.path_restart h1 S 0 A (by omega) (by omega)
    simp only [RecordLoss.pathColumn,Nat.sub_zero,d] at raw
    rw [raw]
    exact ⟨(GreedyFootprint.leaf_bounds _ _ _).1,fun i hi => GreedyFootprint.leaf_mono h1 A i _ hi⟩

/-- The row-two nondivisor forces one further loss after the initial
source-dependent cost, also for peaks in translated columns. -/
theorem translated_source_loss (s i : Nat) (large : 4≤h (2+s) i)
    (marker : ∃ j, i≤j ∧ j≤i+s ∧ ¬ h (2+s) i∣h 2 j) :
    let G := h1 (GreedyFootprint.leaf h1 (2+s) i)
    h (2+s) i+1+(if G%3=0 then 1 else if G%3=2 then 2 else 3)≤G := by
  let k := GreedyFootprint.leaf (d h1 2) s i
  have restart : h (2+s) i=d (d h1 2) s i := d_restart _ _ _ _
  have lower := (GreedyFootprint.leaf_bounds (d h1 2) s i).2.2
  rw [←restart] at lower
  change h (2+s) i≤h 2 k at lower
  have strict : h (2+s) i<h 2 k := by
    apply Nat.lt_of_le_of_ne lower
    intro eq
    have retained : (d h1 2) k=d (d h1 2) s i := eq.symm.trans restart
    obtain ⟨j,lo,hi,breaks⟩ := marker
    apply breaks
    rw [restart]
    exact GreedyFootprint.lossless_divides (d h1 2) s i retained j lo hi
  have raw := (GreedyFootprint.leaf_bounds h1 2 k).2.2
  change h 2 k≤SourceResidueLoss.sourceTwo k at raw
  have cap := SourceResidueLoss.row_two_source_residue_cap k (by omega)
  rw [GreedyFootprint.leaf_restart]
  change h (2+s) i+1+_≤SourceResidueLoss.sourceTwo k
  exact Nat.le_trans (Nat.add_le_add_right strict _) cap

/-- A translated peak of fifteen with a nondivisor in its row-two base
requires a raw half-gap of at least eighteen. -/
theorem fifteen_source_eighteen (s i : Nat) (large : 15≤h (2+s) i)
    (marker : ∃ j, i≤j ∧ j≤i+s ∧ ¬ h (2+s) i∣h 2 j) :
    18≤h1 (GreedyFootprint.leaf h1 (2+s) i) := by
  have cost := translated_source_loss s i (by omega) marker
  dsimp only at cost
  split at cost <;> (try split at cost) <;> omega

/-- The peak of twenty in the alternative requires an ordinary gap of
at least forty-six when the row-two base contains a nondivisor. -/
theorem twenty_source_twenty_three (s i : Nat) (large : 20≤h (2+s) i)
    (marker : ∃ j, i≤j ∧ j≤i+s ∧ ¬ h (2+s) i∣h 2 j) :
    23≤h1 (GreedyFootprint.leaf h1 (2+s) i) := by
  have cost := translated_source_loss s i (by omega) marker
  dsimp only at cost
  split at cost <;> (try split at cost) <;> omega

end Conjecture.FiveWall
