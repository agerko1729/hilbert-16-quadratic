import FenceModel261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Fence
open Chambers.Affine
open Chambers.Single (X Y west east cY)
variable {r : Data} {m : Plane} {f : Coeff} {z : ℝ → Space} {u : Space}

namespace View
variable (h : View r m f)
include h

theorem left (hy : 0 < Y m u) (hv : r.V m u ≤ 0) : r.rail m u ≤ 0 := by
  unfold Data.V at hv
  apply nonpos_of_mul_nonpos_left _ hy
  linarith only [hv,mul_nonneg h.cpos.le (sq_nonneg u.2)]

theorem confine (hz : Trajectory f z) (hw : 0 < (z 0).2) (hy : 0 < Y m (z 0))
    (hv : r.V m (z 0) ≤ 0) (t : ℝ) (ht : 0 ≤ t) : r.V m (z t) ≤ 0 := by
  rcases ht.eq_or_lt with rfl|ht
  · exact hv
  let C := fun t : ℝ => -r.V m (z t)
  have hd : ∀ u, DifferentiableAt ℝ C u := fun u => (h.wall hz u).neg.differentiableAt
  have hb (s) (hs : s ∈ Icc 0 t) (he : C s = 0) : 0 < deriv C s := by
    have hu := h.upper hz hw hy s hs.1
    have hh : r.V m (z s) = 0 := neg_eq_zero.mp he
    have ha := mul_neg_of_neg_of_pos (h.quad _ (z s).2 hu.ne') hu
    have hk := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h.drift.le (sq_nonneg (z s).2))
      (h.left hu hh.le)
    change 0 < deriv (-(r.V m ∘ z)) s
    rw [(h.wall hz s).neg.deriv,hh,mul_zero,zero_add]
    exact neg_pos.mpr (add_neg_of_neg_of_nonpos ha hk)
  exact (neg_pos.mp (FourCycles.Excursion.upcross (f:=C) ht (fun u _ => hd u) hb (neg_nonneg.mpr hv))).le

theorem stays (hz : Trajectory f z) (hw : 0 < (z 0).2) (hy : 0 < Y m (z 0)) (hv : r.V m (z 0) ≤ 0) :
    ∀ q ∈ Limit.omega z, 0 < q.2 := by
  let S := disk ∩ {u | 0 ≤ Y m u} ∩ {u | r.rail m u ≤ 0}
  have hc : IsCompact S := (disk_compact.inter_right (isClosed_le continuous_const (cY _))).inter_right
    (isClosed_le (r.rail_cont _) continuous_const)
  apply Repulsion.stays hc (fun _ h => h.1.1) _ hz hw
    (fun t ht => ⟨⟨hz.1 t,(h.upper hz hw hy t ht).le⟩,h.left (h.upper hz hw hy t ht) (h.confine hz hw hy hv t ht)⟩)
  intro u hu hw' ha
  rw [h.angle] at ha
  have hy' : 0 ≤ u.1.2 := by simpa [Y,hw'] using hu.1.2
  have hx : u.1.1 ≤ r.b*u.1.2 := by simpa [Data.rail,X,Y,hw'] using hu.2
  have ht : u.1.2 = 0 := le_antisymm (le_of_not_gt fun he => h.pole _ _ he hx ha) hy'
  rw [ht,mul_zero] at hx
  have hh := hu.1.1.1
  rw [ht,hw'] at hh
  have he : u.1.1 = -1 := by nlinarith only [hh,hx]
  have hv' : u = west := Prod.ext (Prod.ext he ht) hw'
  rw [hv']
  unfold west radial
  rw [h.high]
  simpa [hom,Offset.Raw.make] using h.lo

end View
end Chambers.Fence
