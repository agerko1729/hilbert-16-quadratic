import WallDirection261
import Encoded261

/-! Strict signs used to distinguish occupied chambers
with two sources. -/
open Function Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Wall
open Chambers.Affine Chambers.Sector
variable {f : Coeff} {m a b : Plane}

def image (w : Pairing) := ang w.1 (act (jac w.1 w.2.1) (w.2.2.1-w.2.1))
def rot (w : Pairing) (v : Plane) := wedge v (act (jac w.1 w.2.2.1) v)
def active (w : Pairing) := 0 < det w.1 w.2.2.1 ∧ 0 < tr w.1 w.2.2.1
def meets (w : Pairing) (v : Plane) := ang w.1 v = 0 ∧ 0 < pole w.1 v ∧ 0 < rot w v
def rise (w : Pairing) := ∃ v, meets w v
def test (i : Bool) (w : Pairing) := active w ∧ (if i then rise w else 0 < image w)

theorem image_cont : Continuous image := by
  unfold image ang hom act jac; fun_prop
theorem rot_cont : Continuous (fun q : Pairing × Plane => rot q.1 q.2) := by
  unfold rot wedge act jac; fun_prop
theorem rot_scale (w : Pairing) (v : Plane) (c : ℝ) : rot w (c • v) = c^2*rot w v := by
  simp [rot,wedge,act]; ring

theorem normal {w : Pairing} (h : rise w) : ∃ v ∈ Metric.sphere (0:Plane) 1, meets w v := by
  obtain ⟨v,ha,hb,hc⟩ := h
  have hn : v ≠ 0 := by intro he; simp [he,rot,wedge] at hc
  let c := ‖v‖⁻¹
  have hp : 0 < c := inv_pos.mpr (norm_pos_iff.mpr hn)
  refine ⟨c • v,?_,by rw [scale_a,ha,mul_zero],?_,?_⟩
  · simp [norm_smul,c,hn]
  · rw [scale_p]; exact mul_pos (pow_pos hp _) hb
  · have he : rot w (c • v) = c^2*rot w v := rot_scale _ _ _
    rw [he]; exact mul_pos (pow_pos hp _) hc

theorem open_rise {w : Pairing} (h : rise w) : ∀ᶠ q in 𝓝 w, rise q := by
  obtain ⟨v,ha,hb,hc⟩ := h
  have hn : v ≠ 0 := by intro he; simp [he,rot,wedge] at hc
  obtain ⟨r,hr,ht,hp⟩ := root_branch' (left_ne_zero_of_mul hb.ne') hn ha
  have hj : Tendsto (fun q : Pairing => (q,r q.1)) (𝓝 w) (𝓝 (w,v)) :=
    tendsto_id.prodMk_nhds (hr ▸ ht.tendsto.comp (continuous_fst.tendsto w))
  filter_upwards [(continuous_fst.tendsto w).eventually hp,
    hj.eventually (pole_cont.continuousAt.eventually_const_lt hb),
    hj.eventually (rot_cont.continuousAt.eventually_const_lt hc)] with q hq hm hs
  exact ⟨r q.1,hq.2,hm,hs⟩

theorem closed_rise {w : Pairing} (hi : ¬badInfinity w.1)
    (hr : ∀ v, ang w.1 v = 0 → 0 < pole w.1 v → rot w v ≠ 0)
    (hn : ¬rise w) : ∀ᶠ u in 𝓝 w, ¬rise u := by
  let B : Set (Pairing × Plane) := {q | ¬meets q.1 q.2}
  have he : {w} ×ˢ Metric.sphere (0:Plane) 1 ⊆ interior B := by
    rintro ⟨w',v⟩ ⟨h',hv⟩
    change w' = w at h'
    subst w'
    have hu : v ≠ 0 := by intro hq; simp [hq] at hv
    rw [mem_interior_iff_mem_nhds]
    rcases eq_or_ne (ang w.1 v) 0 with hz|hz
    · rcases lt_or_gt_of_ne (pole_ne hi hu hz) with ht|ht
      · filter_upwards [pole_cont.continuousAt (x:=(w,v)) |>.eventually_lt_const ht] with y hy
        exact fun hh => hy.not_gt hh.2.1
      have he' : rot w v < 0 :=
        lt_of_le_of_ne (le_of_not_gt (fun he => hn ⟨v,hz,ht,he⟩)) (hr v hz ht)
      filter_upwards [rot_cont.continuousAt (x:=(w,v)) |>.eventually_lt_const he'] with y hy
      exact fun hh => hy.not_gt hh.2.2
    filter_upwards [ang_cont.continuousAt (x:=(w,v)) |>.eventually_ne hz] with y hy
    exact fun hh => hy hh.1
  obtain ⟨A,D,hA,_,hB,hD,hh⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) isOpen_interior he
  filter_upwards [hA.mem_nhds (hB (mem_singleton _))] with y hy hg
  obtain ⟨u,hu,hk⟩ := normal hg
  exact interior_subset (hh (show (y,u) ∈ A ×ˢ D from ⟨hy,hD hu⟩)) hk



def stable (i : Bool) (w : Pairing) :=
  if i then ∀ v, ang w.1 v = 0 → 0 < pole w.1 v → rot w v ≠ 0 else image w ≠ 0

theorem stable_at (i : Bool) {w : Pairing} (hi : ¬badInfinity w.1)
    (hd : det w.1 w.2.2.1 ≠ 0) (ht : 0 < det w.1 w.2.2.1 → tr w.1 w.2.2.1 ≠ 0)
    (hs : active w → stable i w) : ∀ᶠ u in 𝓝 w, test i u ↔ test i w := by
  have ha : Continuous (fun u : Pairing => (u.1,u.2.2.1)) := by fun_prop
  have hu := (Zeros.det_continuous.comp ha).continuousAt (x:=w)
  have hv := (Zeros.tr_continuous.comp ha).continuousAt (x:=w)
  have he : ∀ᶠ u in 𝓝 w, active u ↔ active w := by
    rcases lt_or_gt_of_ne hd with h|h
    · filter_upwards [hu.eventually_lt_const h] with u hg
      exact iff_of_false (fun he => hg.not_gt he.1) (fun he => h.not_gt he.1)
    rcases lt_or_gt_of_ne (ht h) with hh|hh
    · filter_upwards [hv.eventually_lt_const hh] with u hg
      exact iff_of_false (fun he => hg.not_gt he.2) (fun he => hh.not_gt he.2)
    filter_upwards [hu.eventually_const_lt h,hv.eventually_const_lt hh] with u hg hk
    exact iff_of_true ⟨hg,hk⟩ ⟨h,hh⟩
  by_cases hh : active w
  · have hs := hs hh
    cases i
    · have he' : ∀ᶠ x in 𝓝 w, 0 < image x ↔ 0 < image w := by
        rcases lt_or_gt_of_ne (show image w ≠ 0 from hs) with h|h
        · exact (image_cont.continuousAt.eventually_lt_const h).mono fun _ ht => iff_of_false ht.not_gt h.not_gt
        exact (image_cont.continuousAt.eventually_const_lt h).mono fun _ ht => iff_of_true ht h
      exact (he.and he').mono fun _ hx => and_congr hx.1 hx.2
    have he' : ∀ᶠ x in 𝓝 w, rise x ↔ rise w := by
      by_cases ht : rise w
      · exact (open_rise ht).mono fun _ hm => iff_of_true hm ht
      exact (closed_rise hi hs ht).mono fun _ hm => iff_of_false hm ht
    exact (he.and he').mono fun _ hx => and_congr hx.1 hx.2
  filter_upwards [he] with u hu
  exact iff_of_false (fun he => hh (hu.mp he.1)) (fun he => hh he.1)

end Chambers.Wall
