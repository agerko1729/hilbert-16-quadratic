import JettyDoubleAccess261
import JettyTilt261
import StrandTower261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Jetty
open FourCycles Saddle Restoration Confinement One.Stable
open Ascend Ascend.Basin
open Bautin (model)
variable {p:Params} {m:Plane} {x y L I J:ℝ}
open Sct.Jump (Site F decode)
open Sct.Jump.Fade (axis paint ink tower)
open ChamberWeakWall (Wall)
variable {v:Site} {z:Space}

structure Dock (p:Params):Prop extends Wall p where
  dn:p.q<0
namespace Dock
variable (h:Dock p)
include h
theorem theta:0<p.θ:=by
  rw [h.cubic];exact mul_pos h.bp (div_pos (mul_pos (sub_pos.mpr h.toWall.phi) (sub_pos.mpr h.ceiling)) h.toWall.kpos)
theorem strength:5<Focused.strength p:=(large_A h.apos).mp h.star
theorem mark:Basin.Mark p:=by
  have hd:2*(1+p.A)*p.f p.p=2*(p.k-p.p)/p.k:=by
    have ha:=add_pos zero_lt_one h.apos
    unfold Params.f Params.p
    field_simp;ring
  have hk:2*(1+p.A)*p.f p.p<1:=by
    rw [hd,div_lt_one h.toWall.kpos]
    have hs:=h.star
    unfold Params.pStar at hs
    unfold Params.k at hs ⊢
    linarith only [hs,h.lo]
  have hh:Area p:=by
    refine ⟨⟨by linarith only [h.lo],h.hi,h.nz,h.cp.ne',h.theta⟩,h.strength.le,h.zero.ge,?_,h.cubic.ge,?_,?_⟩
    · rw [h.cubic]
      linarith only [mul_lt_mul_of_pos_right hk h.bp]
    · intro _;rw [h.zero,add_zero,h.cubic]
    exact fun he=>(he.not_ge h.cp.le).elim
  exact ⟨hh,h.zero⟩
theorem first:Hopf.first (model p) (Ascend.vertex p)=0:=by
  have hv:p.f p.p=(p.k-p.q*p.A)/(p.k*(1+p.A)^2):=by
    have ht:=add_pos zero_lt_one h.apos
    have hk:=h.toWall.kpos
    unfold Params.f Params.p;field_simp;unfold Params.k;ring
  have hc:=h.cubic
  rw [hv,←mul_div_assoc,eq_div_iff (mul_pos h.toWall.kpos (sq_pos_of_pos (add_pos zero_lt_one h.apos))).ne'] at hc
  have hz:Shelf.grade p=0:=by rw [h.mark.grade];unfold score;linarith only [hc]
  exact (Vale.grade_eq_zero h.mark).mp hz
theorem sound:Trident.Sound p (Ascend.vertex p):=⟨h.mark.toArea,h.dn,h.mark.zero,h.mark.positive,h.apos⟩
end Dock
theorem dock (h:Basin.Mark p) (hq:p.q<0) (hs:5<Focused.strength p)
    (he:Hopf.first (model p) (Ascend.vertex p)=0):Dock p:=by
  have hb:=h.theta.trans h.toArea.back
  have hc:p.p<1:=(div_lt_one (add_pos zero_lt_one h.range.1)).mpr (by linarith)
  have hw:Wall p:=⟨h.range.1,h.ne,by linarith only [h.low],h.high,h.toArea.negative_C hq,hb,h.pole,
    ((div_eq_iff hb.ne').mp (h.rel he)).trans (mul_comm ..),(large_A h.range.1).mpr hs,by unfold Params.k;linarith⟩
  exact ⟨hw,hq⟩
theorem Arrival.dock (w:Arrival p) (hq:w.chart.q<0):Dock w.chart:=
  Jetty.dock (w.mark hq).1 hq (w.turns hq).2 (w.turns hq).1
end Chambers.Jetty