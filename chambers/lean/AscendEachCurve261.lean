import AscendEachMonotone261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets.OneEach
open FourCycles Confinement One.Stable Motion
open Bautin (model)
open Bautin.Sky (Pure Flight)
variable {p : Params} {x : U} {a : Base → Plane} {m : Plane} {s r : ℝ}

namespace Curve
variable {v : Base} {x y z : ℝ}
variable {G:Point→ℝ}
def R (G:Point→ℝ) (z:Point):=fderiv ℝ G z rad
def bend (G:Point→ℝ):=R (R G)
theorem R_reg (h:AnalyticAt ℝ G (x,v)):AnalyticAt ℝ (R G) (x,v):=
  (h.fderiv.contDiffAt.clm_apply contDiffAt_const).analyticAt
theorem R_deriv (h:AnalyticAt ℝ G (x,v)):HasDerivAt (fun t=>G (t,v)) (R G (x,v)) x:=
  h.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x v)) rfl
theorem R_near (h:AnalyticAt ℝ G (x,v)):deriv (fun t=>G (t,v)) =ᶠ[𝓝 x] (fun t=>R G (t,v)):=by
  have hc:ContinuousAt (fun t:ℝ=>(t,v)) x:=by fun_prop
  exact (hc.eventually h.eventually_analyticAt).mono fun _ h=>(R_deriv h).deriv
theorem R_eq (h:AnalyticAt ℝ (G) (x,v)):iteratedDeriv 3 (fun t=>G (t,v)) x=R (bend G) (x,v):=by
  rw [iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_one]
  change deriv (deriv (deriv (fun t=>G (t,v)))) x=_
  have he:deriv (deriv (fun t=>G (t,v))) =ᶠ[𝓝 x] (fun t=>R (R (G)) (t,v)):=by
    filter_upwards [(R_near h).eventually_nhds,R_near (R_reg h)] with t ht hu
    have hT:deriv (fun t=>G (t,v)) =ᶠ[𝓝 t] (fun t=>R (G) (t,v)):=ht
    exact hT.deriv_eq.trans hu
  exact he.deriv_eq.trans (R_deriv (R_reg (R_reg h))).deriv
def Conv (G:Point→ℝ) (v:Base) (l r:ℝ):=∀ y∈Ioo l r,AnalyticAt ℝ (G) (y,v) ∧ 0<R (bend G) (y,v)

variable {l r ε:ℝ}
theorem span {G:Point→ℝ} (h:∀ s∈Ioo l r,AnalyticAt ℝ G (s,v))
    (hx:x∈Ioo l r) (hy:y∈Ioo l r) (hxy:x<y):∃ t∈Ioo x y, G (y,v)-G (x,v)=(y-x)*R G (t,v):=by
  have hu(t:ℝ)(ht:t∈Icc x y):=R_deriv (h t ⟨hx.1.trans_le ht.1,ht.2.trans_lt hy.2⟩)
  obtain ⟨t,ht,he⟩:=exists_hasDerivAt_eq_slope (fun z=>G (z,v)) (fun z=>R G (z,v)) hxy
    (fun t ht=>(hu _ ht).continuousAt.continuousWithinAt) (fun t ht=>hu _ (Ioo_subset_Icc_self ht))
  refine ⟨t,ht,?_⟩
  linarith only [(eq_div_iff (sub_ne_zero.mpr hxy.ne')).mp he]

namespace Conv
variable (h:Conv G v l r)
include h
theorem inc:StrictMonoOn (fun z=>bend G (z,v)) (Ioo l r):=by
  intro x hx y hy hh
  obtain ⟨t,ht,he⟩:=span (G:=bend G) (fun _ ht=>R_reg (R_reg (h _ ht).1)) hx hy hh
  exact sub_pos.mp (he.symm ▸ mul_pos (sub_pos.mpr hh) (h t ⟨hx.1.trans ht.1,ht.2.trans hy.2⟩).2)

theorem slopes (hx:x∈Ioo l r) (hy:y∈Ioo l r) (hh:x<y):
    (0≤bend G (x,v) → R G (x,v)≤R G (y,v)) ∧ (bend G (y,v)≤0 → R G (y,v)≤R G (x,v)):=by
  obtain ⟨t,ht,he⟩:=span (G:=R G) (fun _ ht=>R_reg (h _ ht).1) hx hy hh
  have hu:t∈Ioo l r:=⟨hx.1.trans ht.1,ht.2.trans hy.2⟩
  constructor
  · intro hz
    exact sub_nonneg.mp (he.symm ▸ mul_nonneg (sub_nonneg.mpr hh.le) (hz.trans (h.inc hx hu ht.1).le))
  intro hz
  exact sub_nonpos.mp (he.symm ▸ mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hh.le) ((h.inc hu hy ht.2).le.trans hz))

theorem bound (hx:x∈Ioo l r) (hy:y∈Ioo l r) (hh:x<y) (hm:r-l<ε) (hi:G (x,v)<G (y,v)):
    (0≤bend G (x,v) → G (y,v)-G (x,v)≤ε*R G (y,v)) ∧
    (bend G (y,v)≤0 → G (y,v)-G (x,v)≤ε*R G (x,v)):=by
  obtain ⟨t,ht,he⟩:=span (fun _ ht=>(h _ ht).1) hx hy hh
  change G (y,v)-G (x,v)=(y-x)*R G (t,v) at he
  have hu:t∈Ioo l r:=⟨hx.1.trans ht.1,ht.2.trans hy.2⟩
  have hp:0≤R G (t,v):=(pos_of_mul_pos_right (he ▸ sub_pos.mpr hi) (sub_nonneg.mpr hh.le)).le
  have hl:y-x≤ε:=by linarith only [hx.1,hy.2,hm]
  have hb:0≤ε:=(sub_nonneg.mpr hh.le).trans hl
  refine ⟨fun hv=>he.trans_le (mul_le_mul hl ?_ hp hb),fun hv=>he.trans_le (mul_le_mul hl ?_ hp hb)⟩
  · exact (h.slopes hu hy ht.2).1 (hv.trans (h.inc hx hu ht.1).le)
  exact (h.slopes hx hu ht.1).2 ((h.inc hu hy ht.2).le.trans hv)


end Conv
end Curve

end Chambers.Ascend.Duets.OneEach
