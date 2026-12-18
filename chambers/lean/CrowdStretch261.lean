import CrowdRoots261

/-! If the crowded trace vanishes first, moving the
innermost station toward the axis improves the
angular inequality until the second trace vanishes. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd
open Dual.Tied (wall)
variable {w : Binest.Data} {t : ℝ}

def stretch (w : Binest.Data) (s : ℝ) : Binest.Data := {w with Y:=w.Y-s}
def shift (w : Binest.Data) := (w.left-w.right)/(w.q*(w.A+w.B))
def track (w : Binest.Data) (s : ℝ) : TraceWall.S := ((stretch w s).F (stretch w s).left,w.a,w.b)
@[simp] theorem from_zero (w : Binest.Data) : stretch w 0=w := by simp [stretch]
theorem stretch_left (w : Binest.Data) (s : ℝ) : (stretch w s).left=w.left-w.A*w.q*s := by
  rw [left_form,left_form];unfold Binest.Data.P Binest.Data.D stretch;ring
theorem stretch_right (w : Binest.Data) (s : ℝ) : (stretch w s).right=w.right+w.B*w.q*s := by
  rw [right_form,right_form];unfold Binest.Data.P Binest.Data.D stretch;ring

namespace Roots
variable (h : Roots w)
include h
theorem span : 0<w.q*(w.A+w.B) := mul_pos h.lo (add_pos h.A h.B)
theorem reach : (stretch w (shift w)).left=(stretch w (shift w)).right := by
  rw [stretch_left,stretch_right]
  have hv : shift w*(w.q*(w.A+w.B))=w.left-w.right := div_mul_cancel₀ _ h.span.ne'
  linarith only [hv]
theorem stays (hg : Oval (w.chart w.left)) (ht : t∈Icc 0 (shift w)) :
    Both ((stretch w t).chart (stretch w t).left) w.a w.b := by
  have hx : Roots (stretch w t) :=
    ⟨h.lo,h.hi,h.A,h.B,h.ax,show w.X< -(w.Y-t) by linarith only [h.xy,ht.1]⟩
  have he : (stretch w t).right≤(stretch w t).left := by
    rw [stretch_left,stretch_right]
    linarith only [(le_div_iff₀ h.span).mp ht.2]
  have hu : (stretch w t).left≤w.left := by
    rw [stretch_left];exact sub_le_self _ (mul_nonneg (mul_pos h.A h.lo).le ht.1)
  have hv : (stretch w t).C≤w.C := mul_le_mul_of_nonneg_left (sub_le_self _ ht.1)
    (mul_pos (mul_pos (mul_pos h.lo h.A) h.X) h.B).le
  have hi : Oval ((stretch w t).chart (stretch w t).left) := by
    refine ⟨h.lo,h.hi,?_,zero_lt_one⟩
    exact (add_le_add (pow_le_pow_left₀ (hx.right.le.trans he) hu 2)
      (mul_le_mul_of_nonneg_left hv (show 0≤4*(1-w.q) by linarith only [h.hi]))).trans_lt hg.gap
  exact hx.first hi he

theorem easy (hg : Oval (w.chart w.left)) (hr : w.right≤w.left) : Access (w.F w.left,w.a,w.b) := by
  let v := stretch w (shift w)
  have hh : 0≤shift w := div_nonneg (sub_nonneg.mpr hr) h.span.le
  have hk : v.left=v.right := h.reach
  have ha : Tie (v.chart v.left) v.a v.b := by
    refine ⟨h.stays hg (right_mem_Icc.mpr hh),?_,?_⟩
    · change tr (v.F _) _=0
      rw [v.rateL h.A.ne',sub_self,zero_div]
    change tr (v.F _) _=0
    rw [v.rateR h.B.ne',hk,sub_self,zero_div]
  have hc : Continuous (track w) := by
    unfold track
    simp only [stretch_left,Binest.Data.F,Binest.Data.chart,Offset.Raw.make,Binest.Data.C,Binest.Data.D,
      Binest.Data.J,Binest.Data.E,stretch];fun_prop
  have hpath : JoinedIn wall (track w 0) (track w (shift w)) := by
    have ht := ((convex_Icc (𝕜:=ℝ) 0 (shift w)).isPathConnected (nonempty_Icc.mpr hh)).image hc
    apply (ht.joinedIn _ (mem_image_of_mem _ (left_mem_Icc.mpr hh)) _
      (mem_image_of_mem _ (right_mem_Icc.mpr hh))).mono
    rintro _ ⟨z,hz,rfl⟩
    exact (h.stays hg hz).point
  simpa [track] using ha.access.trans hpath
end Roots
end Chambers.Fence.Crowd
