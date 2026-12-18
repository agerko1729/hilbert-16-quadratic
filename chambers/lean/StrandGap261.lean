import StrandTangent261

/-! The transverse distance from the unstable
    graph has strictly negative logarithmic rate. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Strand
open Chambers.Affine

namespace Thread.Chart
variable {u:Site} {T:Thread u} (c:T.Chart)
abbrev Spot:=Site × Plane
def lower (w:Spot):Trace:=(w.1,w.2.2-w.1.2.2)
def gap (w:Spot):=w.2.1-(c.path (lower w)).1
def scale (w:Spot):=
  let f:=w.1.1
  let x:=w.2.1+(c.path (lower w)).1
  let y:=w.2.2
  f 1+f 3*x+f 4*y-c.slope (lower w)*(f 7+f 9*x+f 10*y)
@[simp] theorem origin (u:Site):lower (u,u.2)=(u,0):=by simp [lower]
theorem to_origin (u:Site):Tendsto lower (𝓝 (u,u.2)) (𝓝 (u,0)):=by
  have hc:Continuous lower:=by unfold lower;fun_prop
  simpa using hc.tendsto (u,u.2)
theorem scale_zero : c.scale (u,u.2)=loss u:=by
  have h:0<spur u:=T.good.above
  have hk:(mat u).1.2≠0:=T.good.2
  have he:spur u+loss u=trace (mat u):=by unfold spur loss rateP rateN;ring
  have hh : (A u).1.1 * (mat u).1.2=spur u-(mat u).2.2:=div_mul_cancel₀ _ hk
  simp only [scale,origin,c.value,c.initial]
  unfold trace at he
  unfold mat Affine.jac at hh he
  linear_combination -he -hh
theorem gap_zero : c.gap (u,u.2)=0:=by simp [gap,c.value]
theorem regular : ContinuousAt c.gap (u,u.2) ∧ ContinuousAt c.scale (u,u.2):=by
  have h₁ : ContinuousAt (fun z=>c.path (lower z)) (u,u.2):=by
    simpa only [ContinuousAt,Function.comp_def,origin] using c.reg.continuousAt.tendsto.comp (to_origin u)
  have h₂ : ContinuousAt (fun z=>c.slope (lower z)) (u,u.2):=by
    simpa only [ContinuousAt,Function.comp_def,origin] using c.slope_at.continuousAt.tendsto.comp (to_origin u)
  refine ⟨continuousAt_snd.fst.sub h₁.fst,?_⟩
  have hv (i:Fin 12):ContinuousAt (fun z:Spot=>z.1.1 i) (u,u.2):=by fun_prop
  have hx:ContinuousAt (fun z:Spot=>z.2.1+(c.path (lower z)).1) (u,u.2):=continuousAt_snd.fst.add h₁.fst
  have hy:ContinuousAt (fun z:Spot=>z.2.2) (u,u.2):=continuousAt_snd.snd
  exact (((hv 1).add ((hv 3).mul hx)).add ((hv 4).mul hy)).sub
    (h₂.mul (((hv 7).add ((hv 9).mul hx)).add ((hv 10).mul hy)))
theorem sign : ∀ᶠ w in 𝓝 (u,u.2), c.scale w<0:=by
  apply c.regular.2.eventually_lt_const
  rw [c.scale_zero];exact T.good.below
def Test (w:Spot):=AnalyticAt ℝ c.path (lower w) ∧ (c.path (lower w)).2=w.2.2 ∧
    (vel w.1.1 w.2).1-c.slope (lower w)*(vel w.1.1 w.2).2=c.scale w*c.gap w
theorem test : ∀ᶠ w in 𝓝 (u,u.2),vel w.1.1 w.1.2=0 → c.Test w:=by
  have ht:=to_origin u
  filter_upwards [ht.eventually c.reg.eventually_analyticAt,ht.eventually c.right,ht.eventually c.tangent_graph]
    with w hd he ht hv
  have hh : (c.path (lower w)).2=w.2.2:=he.trans (by unfold lower;ring)
  refine ⟨hd,hh,?_⟩
  have he' := ht hv
  change (vel w.1.1 (c.path (lower w))).1=c.slope (lower w)*(vel w.1.1 (c.path (lower w))).2 at he'
  simp only [vel,hom,hh,scale,gap] at he' ⊢
  linear_combination he'
theorem rate_at {v:Site} {z:ℝ→Plane} {t:ℝ} (h:c.Test (v,z t)) (hd:HasDerivAt z (vel v.1 (z t)) t):
    HasDerivAt (fun s=>c.gap (v,z s)) (c.scale (v,z t)*c.gap (v,z t)) t:=by
  have hx:HasDerivAt (fun t=>(z t).1) (vel v.1 (z t)).1 t:=hd.fst
  have hy:HasDerivAt (fun t=>(z t).2) (vel v.1 (z t)).2 t:=hd.snd
  have ha:HasDerivAt (fun s=>(c.path (v,s)).1) (c.slope (lower (v,z t))) ((z t).2-v.2.2):=
    (tangent_deriv h.1.differentiableAt).fst
  have hh:=ha.comp_of_eq t (hy.sub_const v.2.2) rfl
  exact (hx.sub hh).congr_deriv h.2.2
end Thread.Chart
end Chambers.Strand
