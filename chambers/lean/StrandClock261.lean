import StrandMatch261
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Analytic linearization in the saddle
    parameter along both infinite tails. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Strand
open Chambers.Affine

namespace Thread
variable {u:Site} (T:Thread u) {z:ℝ→Plane}
theorem tails {H:ℝ→Prop} (h:∀ᶠ t in atBot,H t):∀ᶠ t in atBot,∀ᶠ s in 𝓝 t,H s:=by
  obtain ⟨a,ha⟩:=eventually_atBot.mp h
  filter_upwards [eventually_lt_atBot a] with t ht
  filter_upwards [Iio_mem_nhds ht] with x hx
  exact ha x hx.le

theorem pulse (he:vel u.1 u.2=0) (hz:Tendsto z atBot (𝓝 u.2))
    (hd:∀ᶠ t in atBot,HasDerivAt z (vel u.1 (z t)) t) :
    ∃ g:ℝ→ℝ, ∀ᶠ t in atBot,z t=T.W (u,g t) ∧ HasDerivAt g (spur u*g t) t:=by
  obtain ⟨c⟩:=T.chart
  let g (t:ℝ):=c.i (Chart.lower (u,z t))
  have hh : ∀ᶠ t in atBot,z t=T.W (u,g t):=c.lands he hz hd
  have hg:Tendsto (fun t=>(u,g t)) atBot (𝓝 (u,0)):=tendsto_const_nhds.prodMk_nhds (c.coordinate hz)
  have hk: (tangent T.W (u,0)).2≠0:=by rw [T.base];exact one_ne_zero
  have hn:=((tangent_at T.analytic).continuousAt.snd.eventually_ne hk)
  have hi:Tendsto (fun t=>Chart.lower (u,z t)) atBot (𝓝 (u,0)):=
    (Chart.to_origin u).comp (tendsto_const_nhds.prodMk_nhds hz)
  refine ⟨g,?_⟩
  filter_upwards [tails hh,hd,hg.eventually T.analytic.eventually_analyticAt,hg.eventually T.ode,hg.eventually hn,
    hi.eventually c.analytic.eventually_analyticAt] with t hh hd ha ho hn hi
  have h₀:=hh.self_of_nhds
  have hD:DifferentiableAt ℝ g t:=by
    have hl:DifferentiableAt ℝ (fun s=>Chart.lower (u,z s)) t:=
      (differentiableAt_const _).prodMk (hd.differentiableAt.snd.sub_const u.2.2)
    exact hi.differentiableAt.comp t hl
  have hb:HasDerivAt (fun r=>T.W (u,r)) (tangent T.W (u,g t)) (g t):=tangent_deriv ha.differentiableAt
  have hf:=hb.scomp t hD.hasDerivAt
  have heq:=hd.unique (hf.congr_of_eventuallyEq hh)
  rw [h₀,←ho he] at heq
  have hq:deriv g t=spur u*g t:=mul_right_cancel₀ hn (congrArg Prod.snd heq.symm)
  exact ⟨h₀,hq ▸ hD.hasDerivAt⟩
def pace (u:Site) (x t:ℝ):=x*Real.exp (spur u*t)
def play (x:ℝ) (v:Trace):=T.W (v.1,pace v.1 x v.2)
theorem exact_tail (he:vel u.1 u.2=0) (hz:Tendsto z atBot (𝓝 u.2))
    (hd:∀ᶠ t in atBot,HasDerivAt z (vel u.1 (z t)) t):
    ∃ x,∀ᶠ t in atBot,z t=T.play x (u,t):=by
  obtain ⟨g,hg⟩:=T.pulse he hz hd
  obtain ⟨a,ha⟩:=eventually_atBot.mp hg
  let f:=fun t=>g t*Real.exp (-(spur u*t))
  have hz (t:ℝ) (ht:t<a):HasDerivAt f 0 t:=by
    refine ((ha t ht.le).2.mul (((hasDerivAt_id' t).const_mul (spur u)).neg.exp)).congr_deriv ?_
    dsimp;ring
  refine ⟨f (a-1),?_⟩
  filter_upwards [eventually_lt_atBot a] with t ht
  have he:f t=f (a-1):=isOpen_Iio.is_const_of_deriv_eq_zero isPreconnected_Iio
    (fun s hs=>(hz s hs).differentiableAt.differentiableWithinAt) (fun s hs=>(hz s hs).deriv) ht (sub_lt_self a one_pos)
  rw [←he,(ha t ht.le).1]
  simp [play,pace,f,Real.exp_neg]
end Thread
end Chambers.Strand
