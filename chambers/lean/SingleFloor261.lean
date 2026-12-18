import SingleEast261

/-! Forward confinement in the single-direction model. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Single
open Chambers.Affine Chart Wheel
variable {f g : Coeff} {p : Plane} {u : Space} {z : ℝ → Space}

def B (f : Coeff) (p : Plane) (e : ℝ) (u : Space) := L f p u - e*u.1.1

def R (f g : Coeff) (p : Plane) (e : ℝ) (u : Space) :=
  (X p u-radial g u)*Y p u+(f 6-2*(f 6/4)*radial g u)*u.2^2-e*(compact g u).1.1

theorem cB (f : Coeff) (p : Plane) (e : ℝ) : Continuous (B f p e) := by unfold B L Y; fun_prop

theorem right_le (hu : u ∈ disk) : u.1.1 ≤ 1 := by
  nlinarith only [hu.1,sq_nonneg u.1.2,sq_nonneg u.2]

namespace Center
variable (h : Center f g p)
include h

theorem rateB (hz : Trajectory g z) (e t : ℝ) :
    HasDerivAt (B f p e ∘ z) (R f g p e (z t)) t := by
  have he := ((h.rate hz t).add (((hz.W t).pow 2).const_mul (f 6/4))).sub ((hz.X t).const_mul e)
  exact he.congr_deriv (by simp [R,compact]; ring)

theorem confine (hz : Trajectory g z) (hw : 0 < (z 0).2) (hy : 0 < Y p (z 0)) :
    ∃ e > (0:ℝ), ∀ t ≥ (0:ℝ), 0 ≤ B f p e (z t) := by
  obtain ⟨d,hd,hm⟩ := h.margin
  let e := min d (L f p (z 0))
  have hL (t : ℝ) (ht : 0 ≤ t) : 0 < L f p (z t) :=
    add_pos_of_pos_of_nonneg (h.upper hz hw hy t ht)
      (mul_nonneg (by linarith only [h.model.a]) (sq_nonneg _))
  have he : 0 < e := lt_min hd (hL _ le_rfl)
  have hr (t : ℝ) : e*(z t).1.1 ≤ e := by
    simpa using mul_le_mul_of_nonneg_left (right_le (hz.1 t)) he.le
  have he' : 0 ≤ B f p e (z 0) := sub_nonneg.mpr ((hr 0).trans (min_le_right _ _))
  refine ⟨e,he,?_⟩
  intro t ht
  rcases ht.eq_or_lt with rfl|ht
  · exact he'
  apply le_of_lt
  apply FourCycles.Excursion.upcross (f:=B f p e ∘ z) ht (fun u _ => (h.rateB hz e u).differentiableAt) _ he'
  intro s hs hv
  rw [(h.rateB hz e s).deriv]
  change L f p (z s)-e*(z s).1.1=0 at hv
  have hx : 0 < (z s).1.1 := pos_of_mul_pos_right (by linarith only [hL s hs.1,hv]) he.le
  have hu := h.upper hz hw hy s hs.1
  have hh : L f p (z s) ≤ d := by rw [sub_eq_zero.mp hv]; exact (hr _).trans (min_le_left _ _)
  obtain ⟨hH,hK⟩ := hm _ (hz.1 s) hx.le hu.le hh
  refine pos_of_mul_pos_right ?_ hx.le
  rw [show (z s).1.1 * R f g p e (z s) = Y p (z s)*H g p (z s)+(z s).2^2*K f g (z s) by
    unfold R H K; unfold L at hv
    linear_combination (compact g (z s)).1.1*hv]
  exact add_pos_of_pos_of_nonneg (mul_pos hu hH) (mul_nonneg (sq_nonneg _) hK.le)

theorem stays (hz : Trajectory g z) (hw : 0 < (z 0).2) (hy : 0 < Y p (z 0)) :
    ∀ q ∈ Limit.omega z, 0 < q.2 := by
  obtain ⟨e,he,hB⟩ := h.confine hz hw hy
  let S := disk ∩ {u | 0 ≤ Y p u} ∩ {u | 0 ≤ B f p e u}
  have hc : IsCompact S := (disk_compact.inter_right (isClosed_le continuous_const (cY _))).inter_right
    (isClosed_le continuous_const (cB _ _ _))
  apply Repulsion.stays hc (fun _ h => h.1.1) _ hz hw
    (fun t ht => ⟨⟨hz.1 t,(h.upper hz hw hy t ht).le⟩,hB t ht⟩)
  intro u hu hw' ha
  have ha' : ang f u.1 = 0 := (h.angle _).symm.trans ha
  have hy' : 0 ≤ u.1.2 := by simpa [Y,hw'] using hu.1.2
  have ht : u.1.2 = 0 := le_antisymm (le_of_not_gt fun hpos => (h.model.angular _ hpos).ne' ha') hy'
  have hh : e*u.1.1 ≤ 0 := by simpa [B,L,Y,hw',ht] using hu.2
  have hx : u.1.1 ≤ 0 := le_of_not_gt fun hpos => (mul_pos he hpos).not_ge hh
  have hv := hu.1.1.1
  rw [ht,hw'] at hv
  have hv' : u.1.1 = -1 := by nlinarith only [hv,hx]
  have hu' : u = west := Prod.ext (Prod.ext hv' ht) hw'
  rw [hu']
  unfold west radial
  rw [h.high]
  simpa [hom] using h.model.k

end Center
end Chambers.Single