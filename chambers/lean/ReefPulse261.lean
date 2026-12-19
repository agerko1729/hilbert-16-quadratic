import ReefLens261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Reef
open Offset (Raw)
variable {q B C d τ:ℝ}
open FourCycles.Confinement (Signed ZeroTrace HasRay LyapOrder)
variable {z:Space} {w:Site} {i:Kind}
namespace Lens
open RootsChart
theorem riseT (h:Home z) (H:Guide z):0<factorT (gap H) (center z):=by
  let P:=fun t:ℝ=>eye (z,0,t)
  have ha:AnalyticAt ℝ P 0:=(eyeC h).comp_of_eq (f:=fun t:ℝ=>(z,0,t)) (by apply ContDiffAt.analyticAt;fun_prop) rfl
  let V:=fun t:ℝ=>Signed.timeOf H (Hopf.rad (P t))/2
  have hv:DifferentiableAt ℝ V 0:=by
    have hb:DifferentiableAt ℝ (fun t=>Hopf.rad (P t)) 0:=
      ((Hopf.data_smooth.contDiffAt.analyticAt.differentiableAt.comp _ ha.differentiableAt).prodMk (differentiableAt_const 0))
    exact (((Signed.time_analytic H).differentiableAt.comp (f:=fun t=>Hopf.rad (P t)) 0 hb).div_const 2)
  have h₀:0<V 0:=half_pos ((Hopf.gap_zero H h.flat).self_of_nhds (starts _)).1
  let g:=fun t:ℝ=>gap H (((z,0),0),t)
  have hg:g =ᶠ[𝓝 0] fun t=> Real.exp (t*V t)-1:=by
    have ht:Tendsto P (𝓝 0) (𝓝 (G (axis z),mark)):=ha.continuousAt
    filter_upwards [ht.eventually (Hopf.gap_zero H h.flat)] with t ht
    change Signed.gap H (Hopf.rad (P t))=_
    rw [(ht (starts _)).2,show tr (P t).1 (P t).2=t from speed _]
    unfold V;congr 2;ring
  have hh:HasDerivAt (fun t=> Real.exp (t*V t)-1) (V 0) 0:=by
    simpa using (((hasDerivAt_id' (0:ℝ)).fun_mul hv.hasDerivAt).exp.sub_const 1)
  change 0<dslope g 0 0
  rw [dslope_same,(hh.congr_of_eventuallyEq hg).deriv]
  exact h₀
theorem tune_reg (h:Home z) (H:Guide z):ContDiffAt ℝ 1 (pitch (gap H)) (center z):=by
  have hh:=smooth h H
  exact (((W_smooth hh 1).comp (center z) contDiffAt_fst).div (M_smooth hh 1) (riseT h H).ne')
end Lens
end Chambers.Rock.Reef