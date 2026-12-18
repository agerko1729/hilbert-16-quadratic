import AscendDuetForever261

/-! Strict increase of the return on a neighborhood of a
   neutral crossing along the fixed-intercept tilt. -/
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Ascend.Duets
open FourCycles (Params)
open FourCycles.One.Stable (Cross Drive)
open Bautin (model)
variable {p : Params} {m n : Plane} {r t : ℝ}

structure Guide (p : Params) (t : ℝ) (m : Plane) where
  a : ℝ → Plane
  anchor : a t=m
  smooth : AnalyticAt ℝ a t
  zeros : ∀ᶠ s in 𝓝 t,(move p s).field.eval (a s)=0 ∧ 0<(a s).2

def path (p : Params) (s : ℝ) : Ascend.Base := (p.A,p.e+s*rise p,p.j)
theorem lane (p : Params) (s : ℝ) : Ascend.fit p (path p s)=move p s := (move_eq p s).symm
theorem analytic (p : Params) : ContDiff ℝ ω (path p) := by unfold path;fun_prop

theorem guide (h : LargerSide p) (he : (move p t).field.eval m=0) (hy : 0<m.2)
    (hd : 0<(move p t).field.det m) : Nonempty (Guide p t m) := by
  rw [←lane] at he hd
  obtain ⟨a,ha,hs,hv,_⟩ := Ascend.branch h.hp.2.2.2 hy he hd
  refine ⟨⟨a ∘ path p,ha,hs.comp (analytic p).contDiffAt.analyticAt,?_⟩⟩
  filter_upwards [(analytic p).continuous.continuousAt.eventually
    (hv.and (hs.continuousAt.snd.eventually_mem (Ioi_mem_nhds (ha.symm ▸ hy))))] with s hr
  rwa [lane] at hr

def Guide.Z (g : Guide p t m) (v : Plane) := D (move p v.2) (g.a v.2) v.1
theorem Guide.eq (g : Guide p t m) : (fun x => g.Z (x,t))=D (move p t) m := by simp [Z,g.anchor]
theorem Guide.reg (g : Guide p t m) (h : Cross (move p t) m r) : AnalyticAt ℝ g.Z (r,t) := by
  have hc : ContDiff ℝ ω (fun u => FourCycles.Flow.coefficients (move p u).field) := by
    simpa only [Function.comp_def,lane] using (Ascend.fit_reg p).comp (analytic p)
  exact (Ascend.regular_ray hc.contDiffAt.analyticAt g.smooth
    (by rw [g.anchor];exact h.ray) (by rw [g.anchor];exact h.zero)).1

theorem Guide.push (g : Guide p t m) (h : LargerSide p) (hr : 0<rise p) (hv : Fence.Two.Touch (move p t) m r) :
    0<deriv (fun s => g.Z (r,s)) t := by
  have hG : Cross ((tilt p).shift p t) (g.a t) r := by rw [g.anchor];exact hv.1
  have hR : deriv (FourCycles.rayReturn ((tilt p).shift p t).field (g.a t)) r=1 := by
    rw [g.anchor];exact sub_eq_zero.mp ((FourCycles.Confinement.delta_eq hv.1.ray hv.1.zero).symm.trans hv.2)
  exact (tilt p).increases g.smooth ⟨h.pos,h.left⟩ (fun y hy => (eval_tilt p y).symm ▸ mul_pos hr hy) hG hR


theorem vertical {F : Plane → ℝ} (h : AnalyticAt ℝ F (r,t))
    (hp : 0<deriv (fun y=>F (r,y)) t) :
    ∀ᶠ z in 𝓝 (r,t),z.2<t → F z<F (z.1,t) := by
  let g z := (fderiv ℝ F z) (0,1)
  have hd {z : Plane} (hz : AnalyticAt ℝ F z) :
      HasDerivAt (fun y=>F (z.1,y)) (g z) z.2 :=
    hz.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq z.2
      ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2)) rfl
  have hc : ContinuousAt g (r,t) := h.fderiv.continuousAt.clm_apply continuousAt_const
  have hh : 0<g (r,t) := (hd h).deriv ▸ hp
  obtain ⟨a,ha,b,hb,he⟩ := mem_nhds_prod_iff.mp (h.eventually_analyticAt.and (hc.eventually_mem (Ioi_mem_nhds hh)))
  obtain ⟨s,u,ht,hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp hb
  filter_upwards [prod_mem_nhds ha (Ioo_mem_nhds ht.1 ht.2)] with z hz hv
  have hg (v : ℝ) (hw : v∈Icc z.2 t) := he (a:=(z.1,v)) ⟨hz.1,hu ⟨hz.2.1.trans_le hw.1,hw.2.trans_lt ht.2⟩⟩
  exact FourCycles.Excursion.rises (f:=fun y=>F (z.1,y)) hv
    (fun v hw => (hd (hg v hw).1).continuousAt.continuousWithinAt) (fun v hw => by
      obtain ⟨h₁,h₂⟩ := hg v (Ioo_subset_Icc_self hw)
      rw [(hd h₁).deriv];exact h₂)

end Chambers.Ascend.Duets
