import Conjecture.RecordLoss
import Conjecture.RootLyapunov

namespace Conjecture.PathEnergy

open GreedyFootprint RecordLoss RootLyapunov

/-- A column is read on the first L-floor((L-1)/D) rows of its time interval. -/
def readOnes (a : Nat → Nat) (D A L i : Nat) : Nat :=
  sumRange (fun t => d a t i % 2) A (L - (L-1)/D)

/-- A ribbon records only segment lengths, displacements and offsets.
Each segment has a reference column j at its latest row. The first
index is the earliest row and the second index is the latest row.
The last two indices count segments and sampled odd entries. -/
inductive Ribbon (a : Nat → Nat) (D A : Nat) : Nat → Nat → Nat → Nat → Prop
  | first {t j u} (ht : A ≤ t) (hu : u ≤ (t-A)/D) :
      Ribbon a D A t j 1 (readOnes a D A (t-A+1) (j+u))
  | extend {r t j i m w u} (old : Ribbon a D A r i m w)
      (hrt : r < t) (lo : j ≤ i) (hi : i ≤ j+(t-r)) (hu : u ≤ (t-r-1)/D) :
      Ribbon a D A t j (m+1) (w + readOnes a D (r+1) (t-r) (j+u))

def charge (V x : Nat) : Nat := if V ≤ x then (x-2)^2 else 0

/-- Energy on rows [A,A+L) and columns [0,C). -/
def energy (a : Nat → Nat) (V A L C : Nat) : Nat :=
  sumRange (fun i => sumRange (fun t => charge V (d a t i)) A L) 0 C

private theorem cat (f : Nat → Nat) (A n k : Nat) :
    sumRange f A (n+k) = sumRange f A n + sumRange f (A+n) k := by
  induction k with
  | zero => simp [sumRange]
  | succ k ih =>
    rw [Nat.add_succ, sumRange, ih]; conv => rhs; rhs; rw [sumRange]
    rw [Nat.add_assoc A, Nat.add_assoc]

private theorem subrange (f : Nat → Nat) (A n m k : Nat) (h : m+k ≤ n) :
    sumRange f (A+m) k ≤ sumRange f A n := by
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le h
  rw [hv, cat f A (m+k), cat f A m]; omega

private theorem energy_cat (a : Nat → Nat) (V A n k C : Nat) :
    energy a V A (n+k) C = energy a V A n C + energy a V (A+n) k C := by
  unfold energy
  simp only [cat _ A n k, sumRange_add]

private theorem scaled_sum (f : Nat → Nat) (A n c : Nat) :
    sumRange (fun i => c * f i) A n = c * sumRange f A n := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => simp only [sumRange, ih, Nat.mul_add]

private theorem pick (f : Nat → Nat) (j n : Nat) :
    ∃ u ≤ n, (n+1)*f (j+u) ≤ sumRange f j (n+1) := by
  induction n with
  | zero => exact ⟨0, by omega, by simp [sumRange]⟩
  | succ n ih =>
    obtain ⟨u,hu,he⟩ := ih
    by_cases h : f (j+u) ≤ f (j+(n+1))
    · refine ⟨u, by omega, ?_⟩
      rw [Nat.succ_mul, sumRange]; omega
    · refine ⟨n+1, by omega, ?_⟩
      have := Nat.mul_le_mul_left (n+1) (Nat.le_of_not_ge h)
      rw [Nat.succ_mul, sumRange]; omega

private theorem join (q x y : Nat) (hq : 1 ≤ q) :
    (q-1)*(x+y)^2 ≤ q*(q-1)*x^2 + q*y^2 := by
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hq
  rw [hv, show 1 + v - 1 = v by omega]
  have h : 2*(v*x)*y ≤ (v*x)^2 + y^2 := by
    generalize v*x = t
    rcases Nat.le_total t y with h|h
    · obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le h
      rw [hz]; grind
    · obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le h
      rw [hz]; grind
  have he : v*(x+y)^2 + ((v*x)^2+y^2) =
      ((1+v)*v*x^2 + (1+v)*y^2) + 2*(v*x)*y := by grind
  omega

private theorem cell (q x V : Nat) (hq : 2 ≤ q) (hv : V ≤ q) (hd : q ∣ x) :
    q*(q-1)*(x%2) ≤ 6 * charge V x := by
  by_cases hx : x%2 = 0
  · simp [hx]
  have h3 : 3 ≤ q := by
    by_cases he : q = 2
    · rw [he] at hd
      exact False.elim (hx (Nat.mod_eq_zero_of_dvd hd))
    · omega
  have hle := Nat.le_of_dvd (by omega : 0 < x) hd
  rw [charge, ite_eq_left (by omega), show x%2 = 1 by omega, Nat.mul_one]
  have hl : q ≤ 3*(x-2) := by omega
  have hr : q-1 ≤ 2*(x-2) := by omega
  exact Nat.le_trans (Nat.mul_le_mul hl hr) (by grind)

private theorem fill (a : Nat → Nat) (q A t j : Nat) (_ht : A ≤ t)
    (base : ∀ i, j ≤ i → i ≤ j+(t-A) → q ∣ d a A i) :
    ∀ k u, k+u ≤ t-A → q ∣ d a (A+k) (j+u) := by
  intro k
  induction k with
  | zero => intro u hu; exact base _ (by omega) (by omega)
  | succ k ih =>
    intro u hu
    have h1 := ih u (by omega)
    have h2 := ih (u+1) (by omega)
    change q ∣ absDiff (d a (A+k) (j+u)) (d a (A+k) (j+u+1))
    exact Nat.dvd_add (Nat.dvd_sub h1 h2) (Nat.dvd_sub h2 h1)


private theorem sample (a : Nat → Nat) (D V q A t j C : Nat) (hD : 1 ≤ D)
    (hq : 2 ≤ q) (hv : V ≤ q) (ht : A ≤ t) (fit : j+(t-A) < C)
    (hit : d a t j = q)
    (base : ∀ i, j ≤ i → i ≤ j+(t-A) → q ∣ d a A i) :
    (q-2)^2 ≤ energy a V A (t-A+1) C ∧
    ∃ u ≤ (t-A)/D, q * (q-1) * (readOnes a D A (t-A+1) (j+u))^2 ≤
      6 * D * energy a V A (t-A+1) C := by
  let L := t-A+1
  let B := (t-A)/D
  let F := fun i => sumRange (fun r => charge V (d a r i)) A L
  have hB : B ≤ t-A := Nat.div_le_self _ _
  have localE (i : Nat) (hi : i<C) : F i ≤ energy a V A L C := by
    have := subrange F 0 C i 1 (by omega)
    simpa only [Nat.zero_add, Nat.add_zero, sumRange, energy, F] using this
  constructor
  · apply Nat.le_trans _ (localE j (by omega))
    unfold F L
    rw [sumRange, show A + (t-A) = t by omega, hit, charge, ite_eq_left hv]
    omega
  obtain ⟨u,hu,hpick⟩ := pick F j B
  have hsum : (B+1)*F (j+u) ≤ energy a V A L C := by
    have := subrange F 0 C j (B+1) (by omega)
    rw [Nat.zero_add] at this
    exact Nat.le_trans hpick this
  refine ⟨u, hu, ?_⟩
  let W := readOnes a D A L (j+u)
  have hw : W ≤ L := by
    have low (r : Nat) : sumRange (fun s => d a s (j+u) % 2) A r ≤ r := by
      induction r with
      | zero => simp [sumRange]
      | succ r ih => rw [sumRange]; omega
    exact Nat.le_trans (low _) (Nat.sub_le ..)
  have hh : q*(q-1)*W ≤ 6 * F (j+u) := by
    let f := fun s => d a s (j+u) % 2
    let g := fun s => charge V (d a s (j+u))
    have mono : sumRange (fun s => q*(q-1)*f s) A (L-B) ≤
        sumRange (fun s => 6*g s) A (L-B) := by
      apply sumRange_mono
      intro k hk
      exact cell q _ V hq hv (fill a q A t j ht base k u (by unfold L at hk; omega))
    rw [scaled_sum f, scaled_sum g] at mono
    have small := subrange g A L 0 (L-B) (by omega)
    rw [Nat.add_zero] at small
    exact Nat.le_trans mono (Nat.mul_le_mul_left 6 small)
  have hlen : L ≤ D * (B+1) := by
    have := Nat.mod_add_div (t-A) D
    have := Nat.mod_lt (t-A) hD
    unfold L B
    rw [Nat.mul_succ]
    omega
  change q*(q-1)*W^2 ≤ 6*D*energy a V A L C
  calc
    _ = q*(q-1)*W*W := by rw [Nat.pow_two, ← Nat.mul_assoc]
    _ ≤ 6 * F (j+u) * (D * (B+1)) := Nat.mul_le_mul hh (Nat.le_trans hw hlen)
    _ = 6*D*((B+1)*F (j+u)) := by grind
    _ ≤ _ := Nat.mul_le_mul_left _ hsum

private def val (a : Nat → Nat) (S t : Nat) := d a t (pathColumn a S t)

private theorem segment (a : Nat → Nat) (S r t : Nat) (hr : r ≤ t) (ht : t ≤ S) :
    val a S t ≤ val a S r ∧ pathColumn a S t ≤ pathColumn a S r ∧
    pathColumn a S r ≤ pathColumn a S t+(t-r) := by
  have h := leaf_bounds (d a r) (t-r) (pathColumn a S t)
  rw [← path_restart a S r t hr ht, ← d_restart, show r+(t-r)=t by omega] at h
  exact ⟨h.2.2,h.1,h.2.1⟩

private theorem segment_base (a : Nat → Nat) (S r t : Nat) (hr : r ≤ t) (ht : t ≤ S)
    (he : val a S r = val a S t) :
    ∀ i, pathColumn a S t ≤ i → i ≤ pathColumn a S t+(t-r) →
      val a S t ∣ d a r i := by
  have htop : d (d a r) (t-r) (pathColumn a S t) = val a S t := by
    rw [← d_restart, show r+(t-r)=t by omega]; rfl
  have hl := lossless_divides (d a r) (t-r) (pathColumn a S t)
    (by rw [htop, ← path_restart a S r t hr ht]; exact he)
  rw [htop] at hl
  exact hl


private theorem segments (a : Nat → Nat) (S V D A t : Nat)
    (hv : 2 ≤ V) (hD : 1 ≤ D) (ha : A ≤ t) (ht : t ≤ S) (hV : V ≤ val a S t) :
    ∃ m w, Ribbon a D A t (pathColumn a S t) m w ∧
      m + val a S t ≤ val a S A + 1 ∧
      sumRange (fun q => (q-2)^2) (val a S t) m ≤ energy a V A (t-A+1) (S-A+1) ∧
      (val a S t - 1) * w^2 ≤ 6 * D * energy a V A (t-A+1) (S-A+1) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    let q := val a S t
    let j := pathColumn a S t
    let C := S-A+1
    have hq : 2 ≤ q := Nat.le_trans hv hV
    obtain ⟨r,⟨hr,he⟩,hfirst⟩ := least_nat_witness
      (P := fun r => A ≤ r ∧ val a S r = q) ⟨t,ha,rfl⟩
    have hrt := hfirst t ⟨ha,rfl⟩
    have hf : j+(t-r)<C := by
      have := pathColumn_fit a S t
      unfold j C
      omega
    obtain ⟨hs,u,hu,hcharge⟩ := sample a D V q r t j C hD hq hV hrt hf rfl
      (segment_base a S r t hrt ht he)
    let x := readOnes a D r (t-r+1) (j+u)
    change q*(q-1)*x^2 ≤ 6*D*energy a V r (t-r+1) C at hcharge
    by_cases hsame : r = A
    · subst r
      refine ⟨1,x,Ribbon.first ha (by simpa using hu : u ≤ (t-A)/D),?_,?_,?_⟩
      · change 1 + q ≤ val a S A + 1
        omega
      · simpa [sumRange] using hs
      · have hw : q-1 ≤ q*(q-1) := Nat.le_mul_of_pos_left _ (by omega)
        exact Nat.le_trans (Nat.mul_le_mul_right _ hw) hcharge
    · obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      have hp : A ≤ p := by omega
      have hlt : p < t := by omega
      have hseg := segment a S p t (by omega) ht
      have hnew : q < val a S p := by
        have h1 := hseg.1
        change q ≤ val a S p at h1
        have hne : val a S p ≠ q := fun e => by have := hfirst p ⟨hp,e⟩; omega
        omega
      obtain ⟨m,w,hw,hm,hcount,hcost⟩ :=
        ih p hlt hp (by omega) (Nat.le_trans hV (Nat.le_of_lt hnew))
      have hsplit : energy a V A (t-A+1) C =
          energy a V A (p-A+1) C + energy a V (p+1) (t-(p+1)+1) C := by
        rw [show t-A+1 = p-A+1+(t-(p+1)+1) by omega, energy_cat,
          show A+(p-A+1)=p+1 by omega]
      refine ⟨m+1, w+x, ?_, ?_, ?_, ?_⟩
      · have hu' : u ≤ (t-p-1)/D := by rwa [show t-p-1 = t-(p+1) by omega]
        have h := Ribbon.extend hw hlt hseg.2.1 hseg.2.2 hu'
        rw [show t-p = t-(p+1)+1 by omega] at h
        exact h
      · change m+1+q ≤ _
        omega
      · change sumRange _ q (m+1) ≤ energy a V A (t-A+1) C
        rw [hsplit, Nat.add_comm m 1, cat]
        have hcmp : sumRange (fun z => (z-2)^2) (q+1) m ≤
            sumRange (fun z => (z-2)^2) (val a S p) m := by
          have h' : ∀ f b n, sumRange f b n = sumRange (fun z => f (b+z)) 0 n := by
            intro f b n
            induction n with
            | zero => rfl
            | succ n ih => simp only [sumRange, ih, Nat.zero_add]
          rw [h' _ (q+1), h' _ (val a S p)]
          apply sumRange_mono
          intro z _
          exact Nat.pow_le_pow_left (by omega) _
        have hsum := Nat.le_trans hcmp hcount
        simp only [sumRange, Nat.add_zero, Nat.zero_add]
        rw [Nat.add_comm (energy a V A _ C)]
        exact Nat.add_le_add hs hsum
      · change (q-1)*(w+x)^2 ≤ 6*D*energy a V A (t-A+1) C
        rw [hsplit, Nat.mul_add, Nat.add_comm w, Nat.add_comm (6*D*_)]
        apply Nat.le_trans (join q x w (by omega))
        exact Nat.add_le_add hcharge
          (Nat.le_trans (Nat.mul_le_mul_right _ (by omega : q ≤ val a S p - 1)) hcost)

/-- A large tip has a low-weight ribbon throughout any preceding time
window. The same energy bounds the number of segments cubically.
Only heights at least V contribute, and height two costs zero. -/
theorem ribbon_of_large_tip (a : Nat → Nat) (S V D A : Nat)
    (hv : 2 ≤ V) (hD : 1 ≤ D) (ha : A ≤ S) (hV : V ≤ d a S 0) :
    ∃ m w, Ribbon a D A S 0 m w ∧
      m + d a S 0 ≤ d a A (pathColumn a S A) + 1 ∧
      sumRange (fun q => (q-2)^2) (d a S 0) m ≤ energy a V A (S-A+1) (S-A+1) ∧
      (d a S 0 - 1) * w^2 ≤ 6 * D * energy a V A (S-A+1) (S-A+1) := by
  have hp : pathColumn a S S = 0 := by have := pathColumn_fit a S S; omega
  have he : val a S S = d a S 0 := by unfold val; rw [hp]
  have hc := segments a S V D A S hv hD ha (Nat.le_refl _) (by rwa [he])
  rw [he,hp] at hc
  exact hc

end Conjecture.PathEnergy
