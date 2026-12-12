import Gilbreath.SourceGluing
import Gilbreath.BaseInitialization
import Gilbreath.Phase1Host

namespace Gilbreath.TaskGeometry
open Gilbreath.Problem Gilbreath.HostCoverage Gilbreath.Phase1Host Gilbreath.BaseInitialization

theorem generated_shape (X nseg sid L : Nat) (t : Task) (hm : t ∈ tasks X nseg sid L) :
    t = makeTask X nseg t.sid t.coreL ∧ t.coreL < X ∧ 2 ≤ nseg := by
  induction hd : X-L using Nat.strongRecOn generalizing sid L with
  | ind d ih =>
    rw [tasks] at hm
    split at hm
    · rename_i hg
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact ⟨rfl,hg.1,hg.2⟩
      · have hp := task_progress X nseg sid L hg.2 hg.1
        exact ih (X-rawH (makeTask X nseg sid L)) (by omega)
          (sid+1) (rawH (makeTask X nseg sid L)) hm rfl
    · contradiction

theorem generated_alignment (X nseg sid L : Nat) (t : Task)
    (hL : L%30=0) (hm : t ∈ tasks X nseg sid L) : t.coreL%30=0 := by
  induction hd : X-L using Nat.strongRecOn generalizing sid L with
  | ind d ih =>
    rw [tasks] at hm
    split at hm
    · rename_i hg
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact hL
      · have hp := task_progress X nseg sid L hg.2 hg.1
        apply ih (X-rawH (makeTask X nseg sid L)) (by omega)
          (sid+1) (rawH (makeTask X nseg sid L)) ?_ hm rfl
        change (L+(makeTask X nseg sid L).coreSegs*1966080)%30=0
        omega
    · contradiction

theorem pred_mul (n s : Nat) (hn : 1 ≤ n) : (n-1)*s+s=n*s := by
  calc
    (n-1)*s+s=(n-1)*s+1*s := by rw [Nat.one_mul]
    _=(n-1+1)*s := (Nat.add_mul _ _ _).symm
    _=n*s := by rw [Nat.sub_add_cancel hn]

theorem ceil_last (r s : Nat) (hr : 0<r) (hs : 0<s) :
    ((r+s-1)/s-1)*s<r := by
  have hp : 1 ≤ (r+s-1)/s := Nat.div_pos (by omega) hs
  have hh := Nat.div_mul_le_self (r+s-1) s
  have he := pred_mul ((r+s-1)/s) s hp
  omega

theorem selected_core_last (r s n : Nat) (hr : 0<r) (hs : 0<s) (hn : 0<n) :
    ((if r ≥ n*s then n else (r+s-1)/s)-1)*s<r := by
  split
  · rename_i h
    have he := pred_mul n s hn
    omega
  · exact ceil_last r s hr hs

theorem add_halo_last (L X c s : Nat) (_hc : 1≤c) (h : L+(c-1)*s<X) :
    L+(c+(if L+c*s<X then 1 else 0)-1)*s<X := by
  split
  · simpa only [Nat.add_sub_cancel] using ‹L+c*s<X›
  · simpa only [Nat.add_zero] using h

theorem task_last_start (X nseg sid L : Nat) (hn : 2≤nseg) (hL : L<X) :
    L+((makeTask X nseg sid L).coreSegs+(makeTask X nseg sid L).haloSegs-1)*S<X := by
  have hc := (task_shape X nseg sid L hn hL).1
  have hh := selected_core_last (X-L) S (nseg-1) (by omega) (by decide) (by omega)
  change ((if X-L≥span nseg then nseg-1 else (X-L+S-1)/S)-1)*S<X-L at hh
  change L+((if X-L≥span nseg then nseg-1 else (X-L+S-1)/S)+
    (if L+(if X-L≥span nseg then nseg-1 else (X-L+S-1)/S)*S<X then 1 else 0)-1)*S<X
  apply add_halo_last L X _ S hc
  change L+((if X-L≥span nseg then nseg-1 else (X-L+S-1)/S)-1)*S<X
  omega

theorem task_end_bound (X nseg sid L : Nat) (hn : 2≤nseg) (hL : L<X) :
    L+((makeTask X nseg sid L).coreSegs+(makeTask X nseg sid L).haloSegs)*S<X+S := by
  have hh := task_last_start X nseg sid L hn hL
  have hc := task_shape X nseg sid L hn hL
  have he := pred_mul ((makeTask X nseg sid L).coreSegs+(makeTask X nseg sid L).haloSegs) S (by omega)
  omega

theorem byte_start (t : Task) (h : t.coreL%30=0) : 30*(t.coreL/30)=t.coreL := by omega

theorem window_endpoint (X : Nat) (t : Task) (h : t.coreL%30=0) :
    windowH (t.coreL/30) (t.coreSegs+t.haloSegs) X=haloH X t := by
  have he := byte_start t h
  unfold windowH segmentByte haloH
  rw [Nat.mul_add,he]
  change min X (t.coreL+30*(65536*(t.coreSegs+t.haloSegs))) =
    min X (t.coreL+(t.coreSegs+t.haloSegs)*1966080)
  congr 2
  omega

theorem core_endpoint (X : Nat) (t : Task) (h : t.coreL%30=0) :
    windowH (t.coreL/30) t.coreSegs X=coreH X t := by
  have he := byte_start t h
  unfold windowH segmentByte coreH rawH
  rw [Nat.mul_add,he]
  change min X (t.coreL+30*(65536*t.coreSegs)) = min X (t.coreL+t.coreSegs*1966080)
  congr 2
  omega

theorem generated_geometry (X nseg : Nat) (t : Task)
    (hX : X≤10^18) (hm : t ∈ tasks X nseg 0 S) :
    Geometry (t.coreL/30) (t.coreSegs+t.haloSegs) X := by
  have ht := generated_shape X nseg 0 S t hm
  have hshape := task_shape X nseg t.sid t.coreL ht.2.2 ht.2.1
  rw [←ht.1] at hshape
  have hl := tasks_member_start X nseg 0 S t hm
  have ha := generated_alignment X nseg 0 S t (by decide) hm
  have hlast := task_last_start X nseg t.sid t.coreL ht.2.2 ht.2.1
  have hend := task_end_bound X nseg t.sid t.coreL ht.2.2 ht.2.1
  rw [←ht.1] at hlast hend
  refine ⟨by omega,?_,?_,?_⟩
  · change 1966080≤t.coreL at hl
    omega
  · unfold segmentByte
    change t.coreL+(t.coreSegs+t.haloSegs-1)*1966080<X at hlast
    omega
  · unfold segmentByte
    change t.coreL+(t.coreSegs+t.haloSegs)*1966080<X+1966080 at hend
    omega

theorem generated_root_coverage (X nseg : Nat) (t : Task) (outer : SqrtCall (X-1))
    (hm : t ∈ tasks X nseg 0 S) :
    activeRoot (windowH (t.coreL/30) (t.coreSegs+t.haloSegs) X)<baseLimit X outer+1 := by
  have ha := generated_alignment X nseg 0 S t (by decide) hm
  rw [window_endpoint X t ha]
  have hbound : haloH X t≤X := Nat.min_le_left _ _
  have hs := Nat.sqrt_le (haloH X t-1)
  have hh : activeRoot (haloH X t)≤Nat.sqrt (X-1) :=
    (square_bound_iff _ _).mp (by exact Nat.le_trans hs (by omega))
  unfold baseLimit
  rw [limitRoot_exact]
  omega

theorem generated_halo_endpoint (X nseg : Nat) (t : Task) (hm : t∈tasks X nseg 0 S) :
    haloH X t=min X (coreH X t+S) := by
  have ht := generated_shape X nseg 0 S t hm
  have hh := task_halo_endpoint X nseg t.sid t.coreL
  rwa [←ht.1] at hh

theorem generated_halo_positive (X nseg : Nat) (t : Task) (hm : t∈tasks X nseg 0 S) :
    coreH X t<haloH X t ↔ coreH X t<X := by
  rw [generated_halo_endpoint X nseg t hm]
  have hs : 0<S := by decide
  omega

theorem generated_halo_flag (X nseg : Nat) (t : Task) (hm : t∈tasks X nseg 0 S) :
    t.haloSegs = if coreH X t<X then 1 else 0 := by
  have ht := generated_shape X nseg 0 S t hm
  have hh := source_halo_flag X nseg t.sid t.coreL
  rwa [←ht.1] at hh

end Gilbreath.TaskGeometry
