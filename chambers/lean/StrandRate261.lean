import StrandFlight261
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The first parameter variation along the
    saddle tail converges in both coordinates. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Strand
open Chambers.Affine

namespace Thread
variable {u:Site} (T:Thread u)
theorem slowdown {b:ℝ} (hb:0<b) : Tendsto (fun t:ℝ=>t*Real.exp (b*t)) atBot (𝓝 0):=by
  have hc:Tendsto (fun t:ℝ=> -(b*t)) atBot atTop:=tendsto_neg_atBot_atTop.comp (tendsto_id.const_mul_atBot hb)
  have ht:=(Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hc
  have he:=(ht.const_mul (-b⁻¹))
  simpa only [comp_apply,neg_neg,pow_one,←mul_assoc,neg_mul_neg,inv_mul_cancel₀ hb.ne',one_mul,mul_zero] using he
theorem run_at (x:ℝ) (h:Good (mat u)) : Tendsto (fun t:ℝ=>run x (u,t)) atBot (𝓝 (u,0)):=
  (drift x h).comp (tendsto_const_nhds.prodMk tendsto_id)
theorem variation (x:ℝ) (v:Site) : Tendsto (fun t:ℝ=>fderiv ℝ (T.play x) (u,t) (v,0)) atBot
    (𝓝 (fderiv ℝ T.W (u,0) (v,0))):=by
  let a:=fderiv ℝ spur u v
  let w (t:ℝ):Trace:=(v,(x*a)*(t*Real.exp (spur u*t)))
  have he:Tendsto w atBot (𝓝 (v,0)):=by
    have hm:= (slowdown (show 0<spur u from T.good.above)).const_mul (x*a)
    rw [mul_zero] at hm
    exact tendsto_const_nhds.prodMk_nhds hm
  have hf:=T.analytic.fderiv.continuousAt.tendsto.comp (run_at x T.good)
  have hi:Continuous (fun z:(Trace→L[ℝ] Plane)×Trace=>z.1 z.2):=by fun_prop
  apply (hi.continuousAt.tendsto.comp (hf.prodMk_nhds he)).congr'
  filter_upwards [(run_at x T.good).eventually T.analytic.eventually_analyticAt,
    (tendsto_const_nhds.prodMk tendsto_id).eventually (T.flight x)] with t h hp
  let q (s:ℝ):=u+s • v
  have hz:q 0=u:=by simp [q]
  have hd:HasDerivAt q v 0:=by simpa [q] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add u
  have ht:HasDerivAt (fun s=>spur (q s)) a 0:=
    T.good.at_spur.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd hz.symm
  have hu:HasDerivAt (fun s=>run x (q s,t)) (w t) 0:=by
    apply (hd.prodMk (((ht.mul_const t).exp).const_mul x)).congr_deriv
    unfold w
    rw [hz]
    congr 1;ring
  have hh:=h.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hu (by rw [hz])
  have hk:=hp.1.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hd.prodMk (hasDerivAt_const (0:ℝ) t)) (by rw [hz];rfl)
  exact hh.unique hk
end Thread
end Chambers.Strand
