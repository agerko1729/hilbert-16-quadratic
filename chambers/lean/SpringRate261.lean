import SpringLow261
import SpringFold261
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
variable (h:Dock f p M N m) (hr:Ray p r)
def total (p:Raw) (r:ℝ) (m z:Plane):=Chambers.det p.make m*tr p.make z+
      tall p m r*((vel p.make z).2/z.2)+spin p m*(side p r m*feeMain p r z/side p r z)
include h hr in
theorem worth (hy:0<z.2) (hs:0<side p r z) (hz:z≠m):total p r m z<0:=by
  let a:=tall p m r*p.g/(m.2^2*z.2)
  let b:=spin p m*fee p r/(beta p r^2*side p r m*side p r z)
  have he:total p r m z=a*(z.2-m.2)^2+b*(side p r z-side p r m)^2:=by
    unfold total a b
    rw [tall₁ h hy,tall₂ h hr hs]
    linear_combination kills (z:=z) h hr
  rw [he]
  have ha:a<0:=div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (weight_neg h hr) h.family.leading.2.2)
    (mul_pos (sq_pos_of_pos h.up) hy)
  have hb:b<0:=div_neg_of_neg_of_pos (rate h hr)
    (mul_pos (mul_pos (sq_pos_of_pos hr.2.2) (depth h hr)) hs)
  by_cases he:z.2=m.2
  · have hh:side p r z≠side p r m:=by
      intro e
      unfold side at e
      rw [he,sub_left_inj,mul_right_inj' hr.2.2.ne',sub_left_inj] at e
      exact hz (Prod.ext e he)
    exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonpos_of_nonneg ha.le (sq_nonneg _))
      (mul_neg_of_neg_of_pos hb (sq_pos_of_ne_zero (sub_ne_zero.mpr hh)))
  exact add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos ha (sq_pos_of_ne_zero (sub_ne_zero.mpr he)))
    (mul_nonpos_of_nonpos_of_nonneg hb.le (sq_nonneg _))
include h hr in
theorem around (hg:(field p.make).PeriodicOrbit G) (hz:z∈G):0<z.2 ∧ 0<side p r z ∧ z≠m:=by
  have he: (field p.make).eval m=0:=(field_eval ..).trans h.zero
  have ha:=h.room.surround hg
  refine ⟨positive hg ha he h.up hz,?_,fun e=>ha.1 (e ▸ hz)⟩
  have hh:=rotation_aligned hg ha he (frame r) hr.horizon hz
  have he (u:Plane): (field p.make).rotation u (frame r).v=side p r u:=by
    rw [←jac_eq hr]
    simp [FourCycles.Field.rotation,field,frame,Affine.wedge,Raw.make,act,jac,Poly.dx,Poly.dy,Poly.tangent];ring
  rw [he] at hh
  exact pos_of_mul_pos_right hh (by simpa [field,Raw.make,Poly.dx] using h.up.le)
end Slope
end Chambers.Rock.Spring