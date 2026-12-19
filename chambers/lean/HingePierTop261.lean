import HingePierBands261
import HingePierRead261
import HingePierBell261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Affine
open Ore.Gust (Vec raw power)
namespace Pier
variable {f g:Coeff} {m z w u v:Plane} {M N:Matrix2} {p q:Vec} {s t:ℝ}
open FourCycles (Params)
open Ascend.Basin (Mark Area)
open Bautin (model)
open Ascend (vertex omega)
variable {b:Params}
open FourCycles.Oblique (NegativeFrame)
open Trident (Cx Cy)
variable (h:Mark b) (a:NegativeFrame b)

open Rock (neg)
open Rock.Spring.Slope (side bend beta Ray)
open Rock.Spring.Slope.South (E other negative other_eq split jac_eq)
open Crest (Tip)
open FourCycles
theorem Post.tip (h:Post (model b) (vertex b) z) (hb:Mark b):Tip b z:=by
  have he:b.field.eval z=0:=(field_eval (model b) z).trans h.hot.1
  have hy:0<z.2:=(show Aligned (neg b).make z from h.hot.2.2.2).height
  exact ⟨(Crest.up_trace hb.toArea he hy).mp ((field_trace (model b) z).trans_gt h.hot.2.2.1),he,
    (field_det (model b) z).trans_lt h.hot.2.1⟩
set_option maxHeartbeats 1400000 in
theorem hot_tip (h:Mark b) (hq:b.q<0) (hz:Tip b z):Hot (model b) z:=by
  obtain ⟨a⟩:=Oblique.negative_frame h.low hq h.theta
  let r:=a.r
  let p:=neg b
  let k:=other p r
  let m:=vertex b
  have hh:Ray p r:=ray a
  have hu:0<z.2:=h.pos.trans hz.1
  have hC:=h.toArea.negative_C hq
  have hz₀:vel p.make z=0:=(field_eval (model b) z).symm.trans hz.2.1
  have hm₀:vel p.make m=0:=(field_eval (model b) m).symm.trans h.zero
  have hd:0<tr (model b) z:=(field_trace (model b) z).symm.trans_gt ((Crest.up_trace h.toArea hz.2.1 hu).mpr hz.1)
  have he:E p k:=other_eq hq hh
  have hkr:k<r:=(negative hq hC hh).trans hh.1
  have hv:0<side p k m:=by
    rw [←jac_eq he];exact turning h _ (by simp)
  obtain ⟨h₁,h₂⟩:=tilt_pos h a hq
  have h₃:0<Cx a z.2:=h₁.trans (Trident.support a h.toArea hq h.pos hz.1).1
  have h₄:0<Cy a z.2:=by
    have hx:=Trident.xy a hu.ne'
    have hy:=Trident.xy a h.pos.ne'
    have hs:0<Cx a z.2*Cy a z.2:=by
      linarith only [hx,hy,h.flat,(Ascend.Basin.axis_zero h.toArea hz.2.1).2.2.1,mul_pos h₁ h₂]
    exact pos_of_mul_pos_right hs h₃.le
  have hm:=bands a h.zero h.pos
  have hj:=bands a hz.2.1 hu
  have hc:0<side p r z:=hj.1.symm ▸ mul_pos hh.2.2 h₄
  have b₁:bend p r m<0:=hm.2.symm ▸ mul_neg_of_neg_of_pos (neg_neg_of_pos hh.2.2) h₁
  have b₂:bend p r z<0:=hj.2.symm ▸ mul_neg_of_neg_of_pos (neg_neg_of_pos hh.2.2) h₃
  have hx:z.1<0:=by
    rw [Params.nullcline_of_mark hu hz.2.1,Params.xNull_eq]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos h.pos) h.t_pos) hu
  have hm':bend p k m<0:=(warm_less a he hkr (neg_neg_of_pos h.t_pos)
    ((field_trace (model b) m).symm.trans h.weak).ge hq).trans b₁
  have hz':bend p k z<0:=(warm_less a he hkr hx hd.le hq).trans b₂
  have hk:0<side p k z:=pos_of_mul_neg_left
    (by linarith only [split he hz₀,split he hm₀,mul_neg_of_pos_of_neg hv hm']:side p k z*bend p k z<0) hz'.le
  exact ⟨hz₀,(field_det (model b) z).symm.trans_lt hz.2.2,hd,Hinge.aligned hq hh hu hc hk⟩
theorem top (h:Mark b) (hq:b.q<0) (hz:Tip b z):Post (model b) (vertex b) z:=
  ⟨⟨Corners.ChamberTag hq (h.toArea.negative_C hq) rfl rfl rfl,(field_eval ..).symm.trans h.zero,
    (field_det ..).symm.trans_gt h.positive⟩,(field_trace ..).symm.trans h.weak,turning h,hot_tip h hq hz⟩

end Pier

end Chambers.Hinge
