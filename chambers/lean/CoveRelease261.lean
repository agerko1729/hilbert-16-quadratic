import CoveCurrent261

/-! Uniform loop avoidance for the split thickening of
    a favorable direction on the affine wall. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Cove
open FourCycles
variable {v:Site} {m:Plane} {p:Params} {z:ℝ}
open Fade (tower axis is_tower Domain)
variable {f:Coeff} {b:Plane} {P:ℝ→Plane} {x y:ℝ}

namespace Current
variable (g:Current b P) {c:Knot (map b)} (p:Board (map b) c)
include g
theorem lower (hh:deriv (p.gap ∘ map ∘ P) 0<0):
    (∀ᶠ x in 𝓝 (0:ℝ),deriv (p.gap ∘ tower ∘ splash P x) 0<0) ∧
    ∀ᶠ z:Plane in 𝓝 (0,0),0<z.2 → p.gap (send P z)<0:=by
  let R(z:Plane):=p.gap (send P z)
  have hr(x:ℝ):AnalyticAt ℝ R (x,0):=by
    have hw:AnalyticAt ℝ p.gap (send P (x,0)):=by rw [g.begin];exact p.analytic
    exact hw.comp (g.reg' x)
  have hi:(fun t=>R (0,t)) =ᶠ[𝓝 0] p.gap ∘ map ∘ P:=g.back.mono fun _ h=>congrArg p.gap h
  have hv:=hi.deriv_eq.trans_lt hh
  have he(x:ℝ):deriv (fun t=>R (x,t)) 0=fderiv ℝ R (x,0) (0,1):=
    ((hr x).differentiableAt.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_const _ x).prodMk (hasDerivAt_id' _))).deriv
  have ht:ContinuousAt (fun x:ℝ=>fderiv ℝ R (x,0) (0,1)) 0:=
    (((hr 0).fderiv.continuousAt.clm_apply continuousAt_const).comp (f:=fun t:ℝ=>(t,0)) (x:=0) (by fun_prop))
  constructor
  · exact (ht.eventually_lt_const ((he 0).symm.trans_lt hv)).mono fun x h=>(he x).trans_lt h
  have hn:0<deriv (fun t=> -R (0,t)) 0:=by simpa using neg_pos.mpr hv
  filter_upwards [Fade.Patch.growth (hr 0).neg.contDiffAt hn] with z h ht
  have he:=neg_lt_neg_iff.mp (h ht)
  change p.gap (send P z)<p.gap (send P (z.1,0)) at he
  rwa [g.begin,p.zero] at he

theorem launch:(∀ᶠ x in 𝓝 (0:ℝ),0<x → Lane (map b) (splash P x)) ∧
    ∀ᶠ z:Plane in 𝓝 (0,0),0<z.2 → High (decode (send P z)) → ¬circuit (F (send P z)):=by
  have ht:Tendsto (send P) (𝓝 (0,0)) (𝓝 (map b)):=by rw [←g.begin 0];exact (g.reg' _).continuousAt.tendsto
  have hk(x:ℝ):ContDiffAt ℝ 1 (splash P x) 0:=
    ((g.reg x).comp (f:=fun t:ℝ=>(x,t)) (x:=0) (analyticAt_const.prod analyticAt_id)).contDiffAt
  rcases g.leave with hc|⟨c,p,hc⟩
  · exact ⟨.of_forall fun x hx=>⟨g.start _,hk _,fun _ _ hy he=>g.fall hx hy he,.inl hc⟩,
      (ht.eventually (g.chart.proper.well.no_circuit hc)).mono fun _ hh _=>hh⟩
  obtain ⟨ha,hb⟩:=g.lower p hc
  refine ⟨ha.mono fun x h hx=>⟨g.start _,hk _,fun _ _ hy he=>g.fall hx hy he,.inr ⟨c,p,h⟩⟩,?_⟩
  filter_upwards [hb,ht.eventually p.rails] with z h hr ht hw hc
  exact (h ht).ne ((p.exact_event hr hw).mp hc)
theorem region:∀ᶠ z:Plane in 𝓝 (0,0),ContinuousAt (uncurry (splash P)) z ∧ ContinuousAt (send P) z ∧
    (0<z.1 → 0<z.2 → Clean (send P z)):=by
  have ht:Tendsto (uncurry (splash P)) (𝓝 (0,0)) (𝓝 (axis (map b))):=by rw [←g.start 0];exact (g.reg _).continuousAt.tendsto
  filter_upwards [(g.reg 0).eventually_analyticAt,(g.reg' 0).eventually_analyticAt,ht.eventually g.chart.proper.domain.near,
    continuousAt_snd.eventually g.range',g.launch.2] with z h₁ h₂ hd hc hn
  have hh:=on_sheet hd
  exact ⟨h₁.continuousAt,h₂.continuousAt,fun hx hy=>⟨hh,hc.wet (mul_pos hx hy),hn hy hh.well⟩⟩
end Current

end Chambers.Sct.Jump.Shoal.Cove
