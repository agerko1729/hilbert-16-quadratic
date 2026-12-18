import StrandWeakSlide261

/-! Local control of equilibria at a zero-trace limit. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Fade
open FourCycles Confinement
variable {u v:Site} {a:Site→Plane} {f:Coeff} {x:ℝ}
open ChamberTimeIntegral (Column jDir eDir)
open ChamberResponse (yA ye yj b)
open Wire (vector Panel)
variable {p:Params} {c:Knot v}
variable {w:Site} {go:Site×ℝ→Site}

theorem environment (k:Peak v a):∀ᶠ w in 𝓝 v,0≤(decode w).α → Dry w → Peak w a:=by
  have hz:=(works k.q).prodMk k.smooth.continuousAt
  have hd:0<det (F v) (a v):=k.pos.trans_eq (Ascend.determinant ..)
  have hc:ContinuousAt (fun w:Site=>(1+(decode w).A)*(decode w).θ) v:=
    (continuousAt_const.add continuousAt_snd.fst).mul (at_theta k.q k.well.mode.2.2.2)
  filter_upwards [range_near k.well.mode,continuousAt_fst.fst.eventually_lt_const k.well.bound.1.2.1,
    continuousAt_snd.fst.eventually_const_lt k.well.bound.2.1,
    hc.eventually_lt (at_beta k.q k.well.mode.1) k.excess,
    k.smooth.eventually_analyticAt,eventually_eventually_nhds.mpr k.solve,
    hz.eventually (Zeros.det_continuous.continuousAt.eventually_const_lt hd)] with w hp hq hA hb hs he hd ha hh
  have ht:Bounds (decode w):=⟨⟨hp.2.2.1,hq,hp.2.1.ne',Saddle.theta_pos _ hp⟩,hA,ha,hb.le⟩
  have hw:Well (decode w):=⟨hp,ht,fun _ hy=>(other_positive ht hy (fun _ hy hz=>
    (hy.not_gt (hh.high hp ((Ascend.evalu ..).symm.trans hz))).elim)).le⟩
  have hy:=hh.high hp he.self_of_nhds
  have hd':0<(decode w).field.det (a w):=hd.trans_eq (Ascend.determinant ..).symm
  have he':(decode w).field.eval (a w)=0:=(Ascend.evalu ..).trans he.self_of_nhds
  obtain ⟨m,_,_,_,_,hl,hr,_,hk⟩:=limiting_mark _ ht
  have hn:a w=m:=by by_contra hn;exact hd'.not_gt (hk _ hy.le hn he')
  exact ⟨hw,hb,hy,he',hd',by rwa [hn],by rwa [hn],hs,he⟩

theorem here (k:Peak v a) (ha:0<(decode v).α) (hd:Dry v) (hc:¬circuit (F v)):Frame v a:=
  (k.regular_near ha).self_of_nhds hd hc

theorem steps (h:Bed f u) (hv:v∈shell f u) (hz:(decode v).α=0) (hs:0<score (decode v)):
    ∀ᶠ z:Site×ℝ in 𝓝 (v,0),z.1∈room f u → 0<z.2 → Dry (slide (drift (decode v)) z) →
      Well (decode (slide (drift (decode v)) z)) → ¬circuit (F (slide (drift (decode v)) z)):=by
  let X:=drift (decode v)
  have hh:=sliding X v
  by_cases he:circuit (F v)
  swap
  · filter_upwards [hh.start.eventually ((h.well hv).no_circuit he)] with z ht _ _ hd _ using ht hd
  obtain ⟨a,k⟩:=peak (h.well hv) (h.excess hv)
  have hw:=(focus k hz).2
  obtain ⟨c,p,hp⟩:=loop h hv he hz hs
  have ht:HasDerivAt (fun t:ℝ=>p.gap (slide X (v,t))) (fderiv ℝ p.gap v (vector X)) 0:=
    p.analytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (derivative (controls hw).1) hh.home.symm
  filter_upwards [hh.lower p.analytic (ht.deriv.trans_lt hp),hh.start.eventually p.rails,
    continuousAt_fst.eventually (p.room_neg h hv)] with z hl hr hk ha hb _ hw he
  exact ((hl hb).trans (hk ha)).ne ((p.exact_event hr hw).mp he)
end Chambers.Sct.Jump.Fade
