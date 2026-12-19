import SpringAccess261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Spring
open Offset (Raw)
open FourCycles Confinement One.Stable Ascend
open Ascend.Basin.Peak (tail tail_le)
open Ascend.Basin.Vale (passes passage pace)
open Surge.Fold (Book point)
open Surge.Fold.Book (W V)
open Ascend.Basin.Shove (Key)
variable {f:Coeff} {p:Raw} {m:Plane} {G:Set Plane} {x y s t M N:ℝ} {v:Key}
open Chambers.Affine
namespace Slope
variable {r:ℝ} {z:Plane}
namespace South
variable {u w:Plane} {k:ℝ}
def E (p:Raw) (r:ℝ):=(1-p.q)*r^2=p.B*r+p.C
def other (p:Raw) (r:ℝ):=p.B/(1-p.q)-r
theorem other_eq (hq:p.q<0) (hr:Ray p r):E p (other p r):=by
  have ha:0<1-p.q:=by linarith
  unfold E other;field_simp
  linear_combination (1-p.q)*hr.2.1
theorem negative (hq:p.q<0) (hc:0<p.C) (hr:Ray p r):other p r<0:=by
  unfold other
  rw [sub_neg,div_lt_iff₀ (by linarith:0<1-p.q)]
  apply lt_of_mul_lt_mul_right _ hr.1.le
  nlinarith only [hr.2.1,hc]
theorem back (hq:p.q<0) (hc:0<p.C) (hr:E p r) (hn:r<0):beta p r<0:=by
  apply neg_of_mul_pos_left _ hn.le
  unfold E at hr
  unfold beta
  nlinarith only [hr,hc,mul_nonpos_of_nonpos_of_nonneg hq.le (sq_nonneg r)]
theorem split (h:E p r) (he:vel p.make z=0):side p r z*bend p r z+fee p r=0:=by
  have hv:0=(vel p.make z).1-r*(vel p.make z).2:=by simp [he]
  have ha: (vel p.make z).1-r*(vel p.make z).2=p.q*(z.1-r*z.2)^2+p.d*(z.1-r*z.2)+
      p.j-r*p.g-side p r z*z.2:=by
    simp [Raw.make,vel,hom,side,beta]
    unfold E at h
    linear_combination -z.2^2*h
  rw [ha] at hv
  unfold bend cross weight fee D side at *
  linear_combination -(beta p r)^2*hv

variable (hr:E p r)
include hr
theorem jac_eq:Affine.wedge (r,1) (act (jac p.make z) (r,1))=side p r z:=by
  simp [Affine.wedge,act,jac,Raw.make,side,beta]
  unfold E at hr
  linear_combination 2*z.2*hr
theorem first (hd:Double p m):0<side p r m:=by
  rw [←jac_eq hr]
  have h:=Wheel.Wash.focus hd.view.2.2
  have ht:0<(jac p.make m).1.2:=by simpa [jac,Raw.make] using hd.1.pos
  exact pos_of_mul_pos_right (h.sign (e:=(r,1)) (by simp)) ht.le

theorem lower (hk:E p k) (hl:k<r) (hv:0<tr p.make z) (hz:z.1<0) (hq:p.q<0):bend p k z<bend p r z:=by
  have h:(bend p r z-bend p k z)=(r-k)*((1-p.q)*tr p.make z-z.1):=by
    unfold E at hr hk
    unfold bend side cross weight D beta
    simp [tr,Raw.make]
    linear_combination -(1-2*p.q)*z.2*(hr-hk)
  exact sub_pos.mp (h.symm ▸ mul_pos (sub_pos.mpr hl) (sub_pos.mpr (hz.trans
    (mul_pos (by linarith only [hq]) hv))))
end South
end Slope
end Chambers.Rock.Spring