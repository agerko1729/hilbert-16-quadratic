import StrandGap261
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Every solution tending to the saddle in
    negative time eventually lies on the
    analytic outgoing graph. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Strand
open Chambers.Affine

namespace Thread.Chart
variable {u:Site} {T:Thread u} (c:T.Chart)
theorem decaying {g k:ℝ→ℝ} (hg:Tendsto g atBot (𝓝 0)) (h:∀ᶠ t in atBot,k t<0 ∧ HasDerivAt g (k t*g t) t) :
    ∀ᶠ t in atBot,g t=0:=by
  obtain ⟨a,ha⟩:=eventually_atBot.mp h
  let f (s:ℝ):=(g s)^2
  have hf:Tendsto f atBot (𝓝 0):=by simpa [f] using hg.pow 2
  have hm (s:ℝ) (hs:s≤a):HasDerivAt f (2*k s*(g s)^2) s:=by
    apply ((ha s hs).2.pow 2).congr_deriv
    norm_num;ring
  have hd:AntitoneOn f (Iic a):=antitoneOn_of_deriv_nonpos (convex_Iic a)
    (fun s hs=>(hm s hs).continuousAt.continuousWithinAt)
    (fun s hs=>(hm s (show s∈Iic a from interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs=>by
      rw [(hm s (show s∈Iic a from interior_subset hs)).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos two_pos.le (ha s (show s∈Iic a from interior_subset hs)).1.le)
        (sq_nonneg _))
  filter_upwards [eventually_le_atBot a] with t ht
  have hh:f t≤0:=ge_of_tendsto hf ((eventually_le_atBot t).mono (fun _ hv=>hd (hv.trans ht) ht hv))
  exact sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _))
variable {z:ℝ→Plane}
theorem lands (he:vel u.1 u.2=0) (hz:Tendsto z atBot (𝓝 u.2))
    (hd:∀ᶠ t in atBot,HasDerivAt z (vel u.1 (z t)) t) :
    ∀ᶠ t in atBot,z t=c.path (lower (u,z t)):=by
  have ht:Tendsto (fun t=>(u,z t)) atBot (𝓝 (u,u.2)):=tendsto_const_nhds.prodMk_nhds hz
  have hf:Tendsto (fun t=>c.gap (u,z t)) atBot (𝓝 0):=by
    simpa only [comp_def,c.gap_zero] using c.regular.1.tendsto.comp ht
  have hs:=ht.eventually c.test
  have h₀:∀ᶠ t in atBot,c.gap (u,z t)=0:=by
    apply decaying (k:=fun t=>c.scale (u,z t)) hf
    filter_upwards [hs,ht.eventually c.sign,hd] with t h i k
    exact ⟨i,c.rate_at (h he) k⟩
  filter_upwards [hs,h₀] with t hs h₀
  exact Prod.ext (sub_eq_zero.mp h₀) (hs he).2.1.symm
theorem coordinate (hz:Tendsto z atBot (𝓝 u.2)):Tendsto (fun t=>c.i (lower (u,z t))) atBot (𝓝 0):=by
  have ht:Tendsto (fun t=>(u,z t)) atBot (𝓝 (u,u.2)):=tendsto_const_nhds.prodMk_nhds hz
  simpa only [comp_def,c.base] using c.analytic.continuousAt.tendsto.comp ((to_origin u).comp ht)
end Thread.Chart
end Chambers.Strand
