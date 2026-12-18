import CoveTrace261

/-! The two derivatives of the actual incident strands
    give the bounded variational columns. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Cove
open FourCycles
variable {v:Site} {m:Plane} {p:Params} {z:ℝ}
open ChamberAffineSlow (column rhs zeta velo)
variable {b:Plane} {c:Link b} {g:Site→Plane} {j:ℝ}
namespace Leg
variable (L:Trip g c j) (h:Chart b) (hj:j^2=1) {t:ℝ} (ht:j*t≤0)
include h hj ht

theorem ode:∀ᶠ u in 𝓝 (0:ℝ),HasDerivAt (fun s=>line L (u,s))
    (rhs (step b u).1 (K (step b u)) (speed L (u,t)) (line L (u,t))) t:=by
  have hr:Tendsto (fun u:ℝ=>(u,t)) (𝓝 0) (𝓝 (0,t)):=tendsto_id.prodMk_nhds tendsto_const_nhds
  have he:Tendsto (fun u:ℝ=>base L (u,t)) (𝓝 0) (𝓝 (b,c.z t)):=by
    rw [←begin L hj ht];exact (base_reg L h ht).continuousAt.tendsto.comp hr
  filter_upwards [hr.eventually (path_ode L h hj (ht.trans_lt L.pos)),he.fst_nhds.eventually h.near,
    he.eventually ((h.coordinates _).1.continuousAt.eventually_lt_const (xsmall c h t)),
    he.snd_nhds.snd_nhds.eventually_const_lt (below c t).1] with u hu h hx hy
  obtain ⟨hg,hh⟩:=h.motion hu hx hy
  exact hg.prodMk hh

theorem vary:∃ k,(arc c h).Vary (zeta (line L)) (velo (line L)) t k:=by
  have hs:HasDerivAt (fun u=>(step b u).1) 1 0:=(heading b).fst
  have hc:=smooth L h hj ht
  have hh:= (hc.2.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) t)) rfl
  refine ⟨_,ChamberAffineSlow.vary hs h.1.k_deriv hh (by simp) (by simp) ?_ ?_ hc.1 (ode L h hj ht)⟩
  · change speed L (0,t)=pace c t
    rw [speed,comp_apply,begin L hj ht];rfl
  rw [line,comp_apply,begin L hj ht];rfl

theorem column_eq:column (line L) t=fderiv ℝ transform (b,c.z t) (dir b,column (path L) t):=by
  have hg:HasDerivAt (fun u:ℝ=>(u,t)) (1,0) 0:=(hasDerivAt_id' _).prodMk (hasDerivAt_const ..)
  have hp:HasDerivAt (fun u=>path L (u,t)) (column (path L) t) 0:=
    (path_reg L h (ht.trans_lt L.pos)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq _ hg rfl
  have hh:= ((smooth L h hj ht).1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq _ hg rfl
  exact hh.unique (((h.smooth (xsmall c h t)).1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((heading b).prodMk hp) (begin L hj ht).symm)

omit ht in
theorem limit {l:Filter ℝ} (he:Tendsto c.z l (𝓝 (top c))) (hs:Tendsto (fun t=>j*t) l atBot):
    ∃ d,Tendsto (column (line L)) l (𝓝 d):=by
  obtain ⟨d,hd⟩:=L.slope (tangent b)
  have hg:Tendsto (column (path L)) l (𝓝 d):=by
    refine (hd.comp hs).congr' ?_
    filter_upwards [hs.eventually (eventually_lt_atBot L.δ)] with t ht
    exact (derivative L h ht).symm
  have hf:ContinuousAt (fderiv ℝ transform) (b,top c):=
    ((h.smooth (end_side c h).1).1.fderiv_right (m:=1) (by norm_num)).continuousAt
  have hl:Tendsto (fun t=>fderiv ℝ transform (b,c.z t)) l (𝓝 (fderiv ℝ transform (b,top c))):=
    hf.tendsto.comp (tendsto_const_nhds.prodMk_nhds he)
  have hr:Tendsto (fun t=>(dir b,column (path L) t)) l (𝓝 (dir b,d)):=tendsto_const_nhds.prodMk_nhds hg
  have hb:Continuous (fun z:((Plane×Plane)→L[ℝ]Plane)×(Plane×Plane)=>z.1 z.2):=by fun_prop
  refine ⟨_,((hb.tendsto _).comp (hl.prodMk_nhds hr)).congr' ?_⟩
  filter_upwards [hs.eventually (eventually_le_atBot 0)] with t ht
  exact (column_eq L h hj ht).symm
end Leg
end Chambers.Sct.Jump.Shoal.Cove
