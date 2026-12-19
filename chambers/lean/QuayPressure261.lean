import QuayCommon261
import QuaySlope261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Quay
open FourCycles Confinement One.Stable
open Ascend Ascend.Basin
open Bautin (model)
open Ascend.Basin.Vale (Pin echo)
variable {p:Params} {m:Plane} {x y s t l r L I J:ℝ} {a:Patch→Plane} {u v d:Patch} {f:Coeff}
open Sct.Jump (Site Node F decode D dr dr_eq Hit returns window)
open Sct.Jump.Shoal.Keel (Shelf Visits)
open Sct.Jump (B Knot)
open Sct.Jump.Wire.Flex (Panel)
variable {c:Knot v} {z:ℝ}
open Sct.Jump.Reed (lane begin analytic derivative)
open Sct.Jump (scalar)
open Sct.Jump.Reed (edge alpha value)
open FourCycles.Restoration Ascend.Motion
open ChamberSourceVariation (ray)
open Sct.Jump (g g₀ g_smooth view_eq ratio_eq cols)
open Sct.Jump (Guide Rising tune tune_zero)
open Sct.Jump.Shoal.Keel (line line_move linear speed rising descend)

namespace Merger
def pressure (a:Site→Plane) (M:ℝ) (w:Node):=dr a w+M*D a w
theorem protected_side (k:Peak v a) (ha:0<(decode v).α) (h:Inner a v x) (hf:Follows a v x)
    (hd:col (D a) (0,d) (x,v)≠0):
    ∃M,∀ᶠ z:ℝ×ℝ in 𝓝 (x,0),0<z.2→AnalyticAt ℝ (D a) (z.1,line d (v,z.2)) ∧
      0<pressure a M (z.1,line d (v,z.2)):=by
  let M:=(1-col (dr a) (0,d) (x,v))/col (D a) (0,d) (x,v)
  have hu:col (dr a) (0,d) (x,v) + M*col (D a) (0,d) (x,v)=1:=by
    unfold M;rw [div_mul_cancel₀ _ hd];ring
  let A:=k.at_hit h.1.1
  let R:=k.at_slope h.1.1
  have hg:AnalyticAt ℝ (pressure a M) (x,v):=R.add (analyticAt_const.mul A)
  have ht:deriv (fun t=>-pressure a M (x,line d (v,t))) 0<0:=by
    have hh:HasDerivAt (fun t:ℝ=>(x,line d (v,t))) (0,d) 0:=(hasDerivAt_const (0:ℝ) x).prodMk (linear v d)
    have he:(x,v)=(x,line d (v,0)):=by rw [(line_move v d).home]
    have hu':HasDerivAt (fun t:ℝ=>pressure a M (x,line d (v,t))) (col (dr a) (0,d) (x,v)+M*col (D a) (0,d) (x,v)) 0:=
      (R.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hh he).fun_add
        ((A.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hh he).const_mul M)
    rw [hu] at hu'
    exact hu'.neg.deriv.trans_lt (by norm_num)
  have hh:=descend hg.neg ht
  have hs:AnalyticAt ℝ (scalar a v) x:=((h.1.1.ray.regular k.eval).1.sub analyticAt_id)
  have hv:=strong hs (sub_eq_zero.mpr h.1.1.fix) (k.convert.mp h.1).flat (Strong.left k ha h) (hf.right k ha h.1.1) M
  have h₁:ContinuousAt (fun z:ℝ×ℝ=>((z.1,v),z.2)) (x,0):=by fun_prop
  have h₂:Tendsto (fun z:ℝ×ℝ=>(z.1,line d (v,z.2))) (𝓝 (x,0)) (𝓝 (x,v)):=
    continuousAt_fst.tendsto.prodMk_nhds ((line_move v d).start.comp (continuousAt_const.prodMk continuousAt_snd).tendsto)
  refine ⟨M,?_⟩
  filter_upwards [h₁.eventually hh,h₁.fst.eventually A.eventually_analyticAt,
    continuousAt_fst.eventually hv,h₂.eventually A.eventually_analyticAt] with z hh hu hv ht hp
  have he:0≤pressure a M (z.1,v):=by rw [pressure,dr_eq hu.differentiableAt];exact hv
  exact ⟨ht,he.trans_lt (neg_lt_neg_iff.mp (hh hp))⟩

theorem controlled {M:ℝ} (hh:∀t∈Ioo l r,AnalyticAt ℝ (D a) (t,v) ∧ 0<pressure a M (t,v))
    (hy:y∈Ioo l r) (he:Hit a v y):Good a l r (y,v) ∧ 0<dr a (y,v):=by
  have hz:D a (y,v)=0:=sub_eq_zero.mpr he.fix
  have hd:= (hh _ hy).2
  rw [pressure,hz,mul_zero,add_zero] at hd
  let g:=scalar a v
  let f:=weight g M
  have ha (x:ℝ) (hx:x∈Ioo l r):AnalyticAt ℝ g x:=by
    have h:AnalyticAt ℝ (fun t:ℝ=>(t,v)) x:=analyticAt_id.prod analyticAt_const
    exact (hh x hx).1.comp_of_eq h rfl
  have hF (x:ℝ) (hx:x∈Ioo l r):0<deriv f x:=by
    rw [show f=weight g M from rfl,weight_rate (ha x hx)]
    have h:= (hh x hx).2
    rw [pressure,dr_eq (hh x hx).1.differentiableAt] at h
    exact mul_pos (Real.exp_pos _) h
  have hm:StrictMonoOn f (Ioo l r):=strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun t h=>(differentiableAt_of_deriv_ne_zero (hF t h).ne').continuousAt.continuousWithinAt)
    (fun t h=>hF t (interior_subset h))
  have hy':f y=0:=by change Real.exp _*D a (y,v)=0;rw [hz,mul_zero]
  refine ⟨⟨hy,hz,hd.le,fun t ht=>⟨fun hl=>?_,fun hr=>?_⟩⟩,hd⟩
  · exact (neg_of_mul_neg_right ((hm ht hy hl).trans_eq hy') (Real.exp_pos _).le).le
  exact (pos_of_mul_pos_right (hy'.symm.trans_lt (hm hy ht hr)) (Real.exp_pos _).le).le
end Merger
end Chambers.Quay
