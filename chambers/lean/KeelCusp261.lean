import KeelPart261

/-! A return merger at nonexceptional
    homogeneous data is strictly cubic. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Keel
open FourCycles Confinement Wire
variable {v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
namespace Cusp
variable (h:Peak v a) (ha:0<(decode v).α) (u:Inner a v x) (k:Follows a v x) (hq:Fixed v)
include h ha u k
theorem flat (hz : dr a (x,v)=0) : iteratedDeriv 2 (Confinement.delta (decode v).field (a v)) x=0:=by
  let f:=Confinement.delta (decode v).field (a v)
  have hd : deriv f x=0:=(dr_eq (h.at_hit u.1.1).differentiableAt).symm.trans hz
  have hc : ContinuousAt f x:=((u.1.1.ray.regular u.1.1.zero).1.sub analyticAt_id).continuousAt
  have he : f x=0:=sub_eq_zero.mpr u.1.1.fix
  suffices H : deriv (deriv f) x=0 by
    rw [iteratedDeriv_succ,iteratedDeriv_one];exact H
  rcases lt_trichotomy (deriv (deriv f) x) 0 with hh|hh|hh
  · obtain ⟨t,ht,hu⟩:=((k.right h ha u.1.1).and ((isLocalMax_of_deriv_deriv_neg hh hd hc).filter_mono nhdsWithin_le_nhds)).exists
    exact ((hu.trans_eq he).not_gt ht).elim
  · exact hh
  obtain ⟨t,ht,hu⟩:=((Strong.left h ha u).and ((isLocalMin_of_deriv_deriv_pos hh hd hc).filter_mono nhdsWithin_le_nhds)).exists
  exact ((he.symm.trans_le hu).not_gt ht).elim

include hq
theorem third:0 < iteratedDeriv 3 (scalar a v) x:=by
  have hx:=u.1
  apply Ascend.sink_cubic (L:=0) (R:=x+1) (h.need ha hq hx).1 hq.2 ⟨h.good hx.1,h.tr_neg ha⟩ h.height hx.1.ray
  exact ⟨⟨⟨⟨hx.1.ray.pos,lt_add_one x⟩,sub_eq_zero.mpr hx.1.fix⟩,(lowers h hx).2.antisymm
    ((dr_eq (h.at_hit hx.1).differentiableAt).symm.trans hx.2).ge⟩,flat h ha u k hx.2⟩
theorem near (hb:2≤v.2.1) {U:Set ℝ} (hu:U∈𝓝 x):∀ᶠ w in 𝓝 v,∀ y,Hit a w y → y∈U:=by
  apply Filter.mem_iff_ultrafilter.mpr
  intro l hl
  by_contra hn
  have hp:∀ᶠ z in (l:Filter Site),∃ r,Hit a z r ∧ r∉U:=by
    filter_upwards [Ultrafilter.eventually_not.mpr hn] with z hz
    push Not at hz
    exact hz
  obtain ⟨r,hr⟩:=hp.choice
  obtain ⟨y,hy,hh⟩:=h.compact ha (k.clear h hb u.1.1) (tendsto_id.mono_left hl) (hr.mono fun _ h=>h.1)
  have he:x=y:=by
    by_contra hn
    exact (Strong.guarded h ha hq u.1 hh hn).1 (flat h ha u k u.1.2)
  subst y
  obtain ⟨w,hh,h'⟩:=(hr.and (hy.eventually hu)).exists
  exact hh.2 h'
omit h ha u k hq
variable {G:Node→ℝ}
def R (G:Node→ℝ) (z:Node):=fderiv ℝ G z rad
def bend (a:Site→Plane):=R (dr a)
theorem R_reg (h:AnalyticAt ℝ G (x,v)):AnalyticAt ℝ (R G) (x,v):=
  (h.fderiv.contDiffAt.clm_apply contDiffAt_const).analyticAt
theorem R_deriv (h:AnalyticAt ℝ G (x,v)):HasDerivAt (fun t=>G (t,v)) (R G (x,v)) x:=
  h.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x v)) rfl
theorem R_near (h:AnalyticAt ℝ G (x,v)):deriv (fun t=>G (t,v)) =ᶠ[𝓝 x] (fun t=>R G (t,v)):=by
  have hc:ContinuousAt (fun t:ℝ=>(t,v)) x:=by fun_prop
  exact (hc.eventually h.eventually_analyticAt).mono fun _ h=>(R_deriv h).deriv
theorem R_eq (h:AnalyticAt ℝ (D a) (x,v)):iteratedDeriv 3 (scalar a v) x=R (bend a) (x,v):=by
  rw [iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_one]
  change deriv (deriv (deriv (fun t=>D a (t,v)))) x=_
  have he:deriv (deriv (fun t=>D a (t,v))) =ᶠ[𝓝 x] (fun t=>R (R (D a)) (t,v)):=by
    filter_upwards [(R_near h).eventually_nhds,R_near (R_reg h)] with t ht hu
    have hT:deriv (fun t=>D a (t,v)) =ᶠ[𝓝 t] (fun t=>R (D a) (t,v)):=ht
    exact hT.deriv_eq.trans hu
  exact he.deriv_eq.trans (R_deriv (R_reg (R_reg h))).deriv
def Conv (a:Site→Plane) (v:Site) (l r:ℝ):=∀ y∈Ioo l r,AnalyticAt ℝ (D a) (y,v) ∧ returns a v y ∧ 0<R (bend a) (y,v)
include h ha u k hq
theorem box {ε:ℝ} (he:0<ε):∃ l r:ℝ,x∈Ioo l r ∧ r-l<ε ∧ ∀ᶠ w in 𝓝 v,Conv a w l r:=by
  obtain ⟨hh,hu⟩:=h.at_ray u.1.1.ray
  have ht:0<R (bend a) (x,v):=(third h ha u k hq).trans_eq (R_eq hh)
  have hm:AnalyticAt ℝ (R (bend a)) (x,v):=R_reg (R_reg (R_reg hh))
  obtain ⟨V,hV,W,hW,hg⟩:=mem_nhds_prod_iff.mp (hh.eventually_analyticAt.and (hu.and (hm.continuousAt.eventually_const_lt ht)))
  obtain ⟨l,r,hr,hl⟩:=mem_nhds_iff_exists_Ioo_subset.mp hV
  refine ⟨max l (x-ε/3),min r (x+ε/3),⟨max_lt hr.1 (by linarith only [he]),lt_min hr.2 (by linarith only [he])⟩,?_,?_⟩
  · linarith only [le_max_right l (x-ε/3),min_le_right r (x+ε/3),he]
  filter_upwards [hW] with w hw y hy
  exact hg (show (y,w)∈V×ˢW from ⟨hl ⟨(le_max_left ..).trans_lt hy.1,hy.2.trans_le (min_le_left ..)⟩,hw⟩)
end Cusp
end Chambers.Sct.Jump.Shoal.Keel