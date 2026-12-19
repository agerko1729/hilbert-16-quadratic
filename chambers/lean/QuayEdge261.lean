import QuayScene261

/-! A fixed open half-plane above the mark
    catches all caps close to the saddle. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Wire.Flex
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
variable {p:Params}
open ChamberTimeIntegral (Column)
open ChamberEndpointVariation (Family move)

open Strand (Fan)
variable {v:Site} {c:Knot v}
variable {m:Plane} {a:Site→Plane}
structure Edge (p:Params):Prop where
  range:p.saddleRange
  large:1<p.A
  time:0<p.t
  plus:0<p.C
  endAt:slope p p.A<0
  nonpos:p.R p.A≤0
theorem edge (h:Ascend.Basin.Area p) (hq:p.q<0):Edge p:=
  ⟨h.range,by linarith only [h.large],h.t_pos,h.negative_C hq,h.end_slope,h.R_A⟩
theorem Edge.below (h:Edge p) (ha:p.A<m.2) (he:p.field.eval m=0) (hn:p.R y<0):y<m.2:=by
  have hy:=h.range.1.trans ha
  have hr: p.R m.2=0:=(Tests.data h.range he hy).1
  have rise {x:ℝ} (hx:p.A<x) (hz:0≤p.R x):0<slope p x:=
    Chambers.Crest.tips h.large h.time h.plus h.range.1 hx h.endAt (h.nonpos.trans hz)
  by_contra! hxy
  have hu:m.2<y:=hxy.lt_of_ne (fun e=>hn.ne (e ▸ hr))
  have hh:=eventually_nhdsWithin_sign_eq_of_deriv_pos
    (by rw [(slope_deriv p hy.ne').deriv];exact rise ha hr.ge) hr
  obtain ⟨b,hb,ht⟩:=((show ∀ᶠ b in 𝓝[>] m.2,b∈Ioo m.2 y from Ioo_mem_nhdsGT hu).and
    (hh.filter_mono nhdsWithin_le_nhds)).exists
  have hl:=sign_eq_one_iff.mp (ht.trans (sign_pos (sub_pos.mpr hb.1)))
  have H:ContinuousOn p.R (Icc m.2 y):=fun z hz=>
    (slope_deriv p (hy.trans_le hz.1).ne').continuousAt.continuousWithinAt
  obtain ⟨v,hv,hmax⟩:=isCompact_Icc.exists_isMaxOn ⟨b,Ioo_subset_Icc_self hb⟩ H
  have hw:0<p.R v:=hl.trans_le (hmax (Ioo_subset_Icc_self hb))
  have hj:m.2<v:=lt_of_le_of_ne hv.1 fun e=>hw.ne' (e ▸ hr)
  have hj':v<y:=lt_of_le_of_ne hv.2 fun e=>hw.asymm (e.symm ▸ hn)
  have hi:IsLocalMax p.R v:=hmax.isLocalMax (Icc_mem_nhds hj hj')
  exact (rise (ha.trans hj) hw.le).ne' (hi.hasDerivAt_eq_zero (slope_deriv p (hy.trans hj).ne'))
theorem high_mem {P:Site×Plane→Prop} (hm:Info v a c)
    (hp:∀ᶠ z in 𝓝 (v,a v),P z):∃ u,0<u ∧ u<(a v).2 ∧ ∀ᶠ w in 𝓝 v,∀ y:ℝ,u<y → y<(a w).2 →
      P (w,point w y):=by
  have hh:(1+2*v.1.1)*(a v).2≠0:=by
    exact (mul_pos hm.bank hm.positive).ne'
  have hc:ContinuousAt (fun z:Site×ℝ=>(z.1,point z.1 z.2)) (v,(a v).2):=by
    unfold point Params.xNull decode
    fun_prop (disch:=assumption)
  have he:point v (a v).2=a v:=hm.shape.symm
  rw [←he] at hp
  obtain ⟨S,hS,T,hT,hh⟩:=mem_nhds_prod_iff.mp (hc.eventually hp)
  obtain ⟨l,r,hr,ht⟩:=mem_nhds_iff_exists_Ioo_subset.mp hT
  obtain ⟨u,hu,hu'⟩:=exists_between (max_lt hm.positive hr.1)
  refine ⟨u,(le_max_left ..).trans_lt hu,hu',?_⟩
  filter_upwards [hS,hm.smooth.continuousAt.snd.eventually_lt_const hr.2] with w hw hi y h₁ h₂
  exact hh (show (w,y)∈S ×ˢ T from ⟨hw,ht ⟨((le_max_right ..).trans_lt hu).trans h₁,h₂.trans hi⟩⟩)

theorem Panel.receives (p:Panel v c):∃ u,0<u ∧ u<(p.S.a v).2 ∧
    ∀ᶠ w in 𝓝 v,Edge (decode w) → ∀ G,(decode w).field.PeriodicOrbit G → (∃x∈G,u<x.2) → 0<p.gap w:=by
  obtain ⟨b⟩:=p.scene
  obtain ⟨s⟩:=b.signal
  obtain ⟨u,hu,hu',h⟩:=high_mem p.S.info s.detects
  refine ⟨u,hu,hu',?_⟩
  filter_upwards [h,p.rails] with w hh hm hw G hg he
  obtain ⟨y,hy,hy'⟩:=he
  obtain ⟨x,hx⟩:=cap hw.range hg ⟨y,hy,hu.trans hy'⟩
  have hf:=hw.below hm.2.1.some.top ((Ascend.evalu ..).trans hm.1.eval) hx.force
  have hi:=hh x.2 (hy'.trans_le (hx.bound y hy)) hf
  rw [←hx.center] at hi
  exact hi G hw.range.1 hg hx hf

end Chambers.Sct.Jump.Wire.Flex