import JettyMoor261
import JettyGauge261
import JettyCertify261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Jetty
open FourCycles Saddle Restoration Confinement One.Stable
open Ascend Ascend.Basin
open Bautin (model)
variable {p:Params} {m:Plane} {x y L I J:ℝ}
open Sct.Jump.Wire.Flex (Panel)
open Sct.Jump (Knot)
open Vale (Pin)
variable {v:Patch} {s:Plane}
theorem underneath (h:Trident.Sound p m) (ht:p.field.trace m≤0):
    ∃ y,0<y ∧ y<p.A ∧ 0<p.R y:=by
  have hl:m.2≤p.A:=le_of_not_gt fun hn=>ht.not_gt ((Crest.up_trace h.toArea h.mark h.up).mpr hn)
  have hz:=axis_zero h.toArea h.mark
  have hd:deriv p.R m.2<0:=by
    rw [(slope_deriv p h.up.ne').deriv]
    exact neg_of_mul_pos_right (hz.2.2.2.1 ▸ h.det) (neg_nonpos.mpr h.up.le)
  have he:=eventually_nhdsWithin_sign_eq_of_deriv_neg hd hz.2.2.1
  obtain ⟨I,hI,hi⟩:= ((show ∀ᶠ y in 𝓝[<] m.2,y∈Ioo 0 m.2 from Ioo_mem_nhdsLT h.up).and
    (he.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨I,hI.1,hI.2.trans_le hl,sign_eq_one_iff.mp (hi.trans (sign_pos (sub_pos.mpr hI.2)))⟩
theorem gauge (h:Area p) (hs:Crest.Tip p s) {k:ChamberRight.Homoclinic p}
    (he:p.A+k.h=s.2) (hh:ChamberEndpointVariation.Splits k):Nonempty (Panel (code p) k):=by
  obtain ⟨a,ha⟩:=hs.pin h
  apply Sct.Jump.Wire.Flex.make (a:=a) _ hh
  refine ⟨h.bank,ha.smooth,?_,he.trans (congrArg Prod.snd ha.point.symm)⟩
  have hv:ContinuousAt (fun z=>det (model (Basin.form z)) (a z)) (code p):=
    Zeros.det_continuous.continuousAt.comp (Vale.input_reg h.toIndex ha).continuousAt
  have h₀:det (model (Basin.form (code p))) (a (code p))<0:=by
    rw [form_code,ha.point,←field_det,model_field];exact hs.2.2
  filter_upwards [ha.trueAt,hv.eventually_lt_const h₀] with z he hd
  exact ⟨(evalu ..).symm.trans he,hd⟩
theorem detects {u:Patch} {k:Knot u} (P:Panel u k) (hv:P.Rails v)
    (h:Trident.Sound (Basin.form v) m) (ht:(Basin.form v).field.trace m≤0)
    (hg:0<Trident.G (Basin.form v)) (hc:circuit (model (Basin.form v))):P.gap v=0:=by
  have hs:Crest.Tip (Basin.form v) (P.S.a v):=by
    refine ⟨hv.2.1.some.top,(evalu ..).trans hv.1.eval,?_⟩
    rw [←model_field,field_det];exact hv.1.neg
  obtain ⟨a⟩:=bridge h hg hs hc
  obtain ⟨y,hy,hy',hR⟩:=underneath h ht
  obtain ⟨c,t,hc,_,_⟩:=ChamberNegativeAction.connection a (by linarith only [h.low]) h.dn
    (h.toArea.negative_C h.dn) h.alpha (h.theta.trans h.toArea.back) hy hy' hR
  apply P.vanishes hv c
  change P.S.a v=((Basin.form v).xNull ((Basin.form v).A+c.h),(Basin.form v).A+c.h)
  rw [hc];exact Params.nullcline_of_mark (h.pos.trans hs.1) hs.2.1
end Chambers.Jetty