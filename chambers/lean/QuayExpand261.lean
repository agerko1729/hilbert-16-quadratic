import QuayOblique261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Quay
open FourCycles Confinement One.Stable
open Ascend Ascend.Basin
open Bautin (model)
open Ascend.Basin.Vale (Pin echo)
variable {p:Params} {m:Plane} {x y s t l r L I J:ℝ} {a:Patch→Plane} {u v d:Patch} {f:Coeff}
open Motion
namespace Unit
variable (h:Unit p m x) (hp:LeastSide p) (ht:p.field.trace m<0)
include h hp ht
theorem expand (ha:Pin p m a):∃ᶠ z in 𝓝 (code p),∃ L I J,Curl (Basin.form z) (a z) L I J:=by
  let b:=Vale.fixed a p
  have hb:b (Ascend.base p)=m:=ha.point
  have hs:AnalyticAt ℝ b (Ascend.base p):=Vale.fixed_reg ha
  have hm:SinkMode p:=(show SinkSide p from .inl (h.least hp ht)).mode
  obtain ⟨hd,hr,hj,hq⟩:=action hm hb hs h.toCross ht h.flat
  have hv:gapD p b (x,base p)=0:=by simp only [gapD,hb,original];exact sub_eq_zero.mpr h.fix
  have hret:∀ᶠ z in 𝓝 (x,base p),HasRay (fit p z.2).field (b z.2) z.1:=
    (regular_ray (fit_reg p).contDiffAt.analyticAt hs (by simpa [hb] using h.ray) (by simpa [hb] using h.zero)).2
  let k(z:Point):Patch:=((p.q,p.C),z.2)
  have hk:Tendsto k (𝓝 (x,base p)) (𝓝 (code p)):=(continuous_const.prodMk continuous_snd).tendsto _
  have ht':(Basin.form (code p)).field.trace (a (code p))<0:=by simpa [ha.point] using ht
  have hy:0<(a (code p)).2:=by rw [ha.point];exact h.pos
  apply hk.frequently
  have he:∀ᶠ z in 𝓝 (x,base p),(fit p z.2).field.eval (b z.2)=0 ∧
        (fit p z.2).field.trace (b z.2)<0 ∧ 0<(b z.2).2:=
    hk.eventually (ha.trueAt.and (((Jetty.continuity ha).eventually_lt_const ht').and
     (ha.smooth.continuousAt.snd.eventually_const_lt hy)))
  refine ((changes hd hr hj hq).1.and_eventually (he.and (hret.and hd.eventually_analyticAt))).mono ?_
  rintro z ⟨⟨hz,hu⟩,⟨he,ht,hy⟩,hr,hd⟩
  have hc:Cross (fit p z.2) (b z.2) z.1:=⟨he,hy,hr,sub_eq_zero.mp (hz.trans hv)⟩
  exact dip hc ht ((Ascend.radial hd.differentiableAt).trans_lt hu)
theorem G:0<Trident.G p:=by
  apply lt_of_le_of_ne _ (h.cross hp ht).symm
  by_contra! hn
  have hw:=negative (h.least hp ht)
  obtain ⟨a,ha⟩:=existence hw.toIndex h.pos h.zero (good_det h.good)
  have hh:Trident.G (Basin.form (code p))<0:=hn
  obtain ⟨z,⟨L,I,J,hc⟩,hp',hh⟩:=((h.expand hp ht ha).and_eventually ((Trident.vicinity hw hp.right).and
     ((Trident.cont_data hw hp.right m).1.eventually_lt_const hh))).exists
  exact hh.not_ge (generic hc hp'.1)
end Unit

end Chambers.Quay
