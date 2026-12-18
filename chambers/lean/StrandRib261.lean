import StrandTiming261

/-! The graph equation controls the signed
    distance throughout a transverse slab. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Strand
open Chambers.Affine
namespace Thread.Chart
variable {u v:Site} {T:Thread u} (c:T.Chart)
def rib (w:Trace):=(c.path (w.1,w.2-w.1.2.2)).1
theorem anchored : ∀ᶠ v in 𝓝 u,c.rib (v,v.2.2)=v.2.1:=by
  have h:ContinuousAt (fun v:Site=>(v,(0:ℝ))) u:=by fun_prop
  filter_upwards [h.eventually c.left] with v hv
  simp only [T.start,sub_self] at hv
  simp only [rib,sub_self,path,hv,T.start]
theorem smooth_rib:AnalyticAt ℝ c.rib (u,u.2.2):=by
  let H(w:Trace):=(w.1,w.2-w.1.2.2)
  have h:AnalyticAt ℝ H (u,u.2.2):=by apply ContDiffAt.analyticAt;unfold H;fun_prop
  have hd:AnalyticAt ℝ c.path (H (u,u.2.2)):=by simpa [H] using c.reg
  exact analyticAt_fst.comp (hd.comp h)
theorem rib_rate:HasDerivAt (fun s:ℝ=>c.rib (u,u.2.2-s)) (-(A u).1.1) 0:=by
  have he:HasDerivAt (fun s:ℝ=>(c.path (u,s)).1) (c.slope (u,0)) 0:=
    (tangent_deriv c.reg.differentiableAt).fst
  have ht:=he.comp_of_eq (h:=fun s:ℝ=> -s) 0 (hasDerivAt_neg _) (by simp)
  simpa only [comp_def,rib,sub_sub_cancel_left,c.initial,mul_neg_one] using ht

def Across (w:Trace):=∀ x:Plane,x.2=w.2 → c.Test (w.1,x) ∧ ContinuousAt (fun y:Plane=>c.scale (w.1,y)) x
theorem wide : ∀ᶠ w in 𝓝 (u,u.2.2),vel w.1.1 w.1.2=0 → c.Across w:=by
  let P(w:Trace):=(w.1,w.2-w.1.2.2)
  have ht:Tendsto P (𝓝 (u,u.2.2)) (𝓝 (u,0)):=by
    have h:Continuous P:=by unfold P;fun_prop
    simpa [P] using h.tendsto (u,u.2.2)
  filter_upwards [ht.eventually c.reg.eventually_analyticAt,ht.eventually c.right,
    ht.eventually c.tangent_graph,ht.eventually c.slope_at.eventually_analyticAt] with w hd he ht hs hv x hx
  have hh:lower (w.1,x)=P w:=by simp only [lower,P,hx]
  have hd':AnalyticAt ℝ c.path (lower (w.1,x)):=by rwa [hh]
  have he':(c.path (lower (w.1,x))).2=x.2:=by rw [hh,show (c.path (P w)).2=_ from he,hx];unfold P;ring
  constructor
  · refine ⟨hd',he',?_⟩
    have h:=ht hv
    rw [←hh,show (lower (w.1,x)).1.1=w.1.1 from rfl] at h
    simp only [vel,hom,he',scale,gap] at h ⊢
    linear_combination h
  have hh':ContinuousAt (fun t:Plane=>lower (w.1,t)) x:=by unfold lower;fun_prop
  rw [←hh] at hs
  have hy:=hd'.continuousAt.comp (f:=fun t:Plane=>lower (w.1,t)) (x:=x) hh'
  have hz:=hs.continuousAt.comp (f:=fun t:Plane=>lower (w.1,t)) (x:=x) hh'
  unfold scale
  exact (((continuousAt_const.add (continuousAt_const.mul (continuousAt_fst.add hy.fst))).add
    (continuousAt_const.mul continuousAt_snd)).sub (hz.mul ((continuousAt_const.add
    (continuousAt_const.mul (continuousAt_fst.add hy.fst))).add (continuousAt_const.mul continuousAt_snd))))

theorem scaled_rate {z:ℝ→Plane} {t k:ℝ} (h:c.Test (v,z t)) (hd:HasDerivAt z (k • vel v.1 (z t)) t):
    HasDerivAt (fun s=>c.gap (v,z s)) ((k*c.scale (v,z t))*c.gap (v,z t)) t:=by
  have hx:HasDerivAt (fun t=>(z t).1) (k*(vel v.1 (z t)).1) t:=hd.fst
  have hy:HasDerivAt (fun t=>(z t).2) (k*(vel v.1 (z t)).2) t:=hd.snd
  have ha:HasDerivAt (fun s=>(c.path (v,s)).1) (c.slope (lower (v,z t))) ((z t).2-v.2.2):=
    (tangent_deriv h.1.differentiableAt).fst
  have hh:=ha.comp_of_eq t (hy.sub_const v.2.2) rfl
  exact (hx.sub hh).congr_deriv (by linear_combination k*h.2.2)
end Thread.Chart
end Chambers.Strand