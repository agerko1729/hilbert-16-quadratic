import DuplexContact261
import AscendMotion261

/-! Analytic continuation of the mark for the two drives. The
scalar implicit-function argument follows AscendBranch261. -/
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Fence.Two
open FourCycles (Params)
open FourCycles.One.Stable (Drive Cross)
variable {p : Params} {m w : Plane}

theorem smooth (p : Params) : ContDiff ℝ ω (fun w => FourCycles.Flow.coefficients (slide p w).field) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [FourCycles.Flow.coefficients,Params.field,slide,Drive.shift,rise] <;> fun_prop

theorem persists (h : Hub (slide p w)) : ∀ᶠ u in 𝓝 w, Hub (slide p u) := by
  have hC : Continuous (fun u => 1+4*p.k*(slide p u).C) := by unfold slide Drive.shift rise;fun_prop
  have ha : ∀ᶠ u in 𝓝 w, Bay (slide p u) := by
    filter_upwards [hC.continuousAt.eventually_mem (Iio_mem_nhds h.gap)] with u hu
    exact ⟨h.q,h.k,h.A,hu⟩
  obtain ⟨R,_,hR⟩ := Zeros.uniform_bound (leading_of_good_infinity h.toBay.oval.infinity)
  have hb : ∀ᶠ f in 𝓝 (F p w), ∀ z∈Metric.closedBall (0:Plane) R, vel f z=0 → 0<z.2*tr f z := by
    apply (isCompact_closedBall (0:Plane) R).eventually_forall_of_forall_eventually
    intro z _
    have hv : Continuous (fun a : Coeff × Plane => vel a.1 a.2) := by unfold vel hom;fun_prop
    have ht : Continuous (fun a : Coeff × Plane => a.2.2*tr a.1 a.2) := by unfold tr;fun_prop
    by_cases he : vel (F p w) z=0
    swap
    · filter_upwards [hv.continuousAt.eventually_ne he] with v hh he';exact (hh he').elim
    have he' : (slide p w).field.eval z=0 := (Ascend.evalu _ _).trans he
    have hu : 0<z.2*tr (F p w) z := by
      rw [F,←field_trace,spec]
      rcases lt_or_gt_of_ne (h.toBay.off he') with hy|hy
      · exact mul_pos_of_neg_of_neg hy (h.lower he' hy).2
      exact mul_pos hy (h.upper he' hy).2
    filter_upwards [ht.continuousAt.eventually_mem (Ioi_mem_nhds hu)] with v hh _;exact hh
  filter_upwards [ha,(field_cont p).continuousAt.eventually (hb.and hR)] with u hu hv
  apply hu.positive_roots
  intro z hz
  have he := (Ascend.evalu _ _).symm.trans hz
  exact (Ascend.trace _ _).symm ▸ hv.1 _ (hv.2 he) he

theorem implicit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {v : E} {x : ℝ} {f : E × ℝ → ℝ} (hf : AnalyticAt ℝ f (v,x)) (he : f (v,x)=0)
    (hd : deriv (fun t => f (v,t)) x≠0) :
    ∃ a : E → ℝ,a v=x ∧ AnalyticAt ℝ a v ∧ (∀ᶠ z in 𝓝 v,f (z,a z)=0) ∧
      (∀ᶠ z in 𝓝 (v,x),f z=0 ↔ a z.1=z.2) := by
  have hc := hf.contDiffAt (n:=ω)
  have hh : HasDerivAt (fun t => f (v,t)) (fderiv ℝ f (v,x) (0,1)) x :=
    hf.differentiableAt.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x v).prodMk (hasDerivAt_id x))
  rw [hh.deriv] at hd
  have hi : (fderiv ℝ f (v,x) ∘L .inr ℝ E ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hd),?_⟩
    ext
    simp
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  rw [←he]
  exact ⟨hc.implicitFunction hn hi,hc.implicitFunction_apply_self hn hi,
    (hc.contDiffAt_implicitFunction hn hi).analyticAt,hc.eventually_apply_implicitFunction hn hi,
    hc.eventually_apply_eq_iff_implicitFunction hn hi⟩

structure Branch (p : Params) (w m : Plane) where
  mark : Plane → Plane
  at_w : mark w=m
  reg : AnalyticAt ℝ mark w
  zeros : ∀ᶠ u in 𝓝 w, (slide p u).field.eval (mark u)=0 ∧ 0<(mark u).2

theorem branch (h : Hub (slide p w)) (hz : (slide p w).field.eval m=0) (hy : 0<m.2) :
    Nonempty (Branch p w m) := by
  obtain ⟨_,he,hf,_,_⟩ := Ascend.zero_form h.toBay.ascend hz
  let f (x : Plane × ℝ) := (slide p x.1).R x.2
  have hq : 1+2*p.q≠0 := h.toBay.range.2.2.2
  have hv : ContDiffAt ℝ ω (fun x : Plane × ℝ => p.xNull x.2) (w,m.2) := by
    unfold Params.xNull;fun_prop (disch := exact mul_ne_zero hq hy.ne')
  have hv' : ContDiffAt ℝ ω f (w,m.2) := by
    unfold f Params.R
    simp only [slide,Drive.shift,rise,Params.xNull] at hv ⊢
    fun_prop (disch := exact mul_ne_zero hq hy.ne')
  have hd := (FourCycles.Confinement.slope_deriv (slide p w) hy.ne').deriv
  obtain ⟨a,ha,hs,hg,_⟩ := implicit hv'.analyticAt hf (hd.trans_ne
    (h.toBay.ascend.positive (h.slope hy hf).1 hf h.front.le).ne)
  let b (u : Plane) := (p.xNull (a u),a u)
  have hb : b w=m := by simp only [b,ha];exact Prod.ext he.symm rfl
  have hc : AnalyticAt ℝ b w := by
    rw [←ha] at hv
    exact (hv.analyticAt.comp (f:=fun u => (u,a u)) (x:=w) (analyticAt_id.prod hs)).prod hs
  refine ⟨⟨b,hb,hc,?_⟩⟩
  filter_upwards [hg,hs.continuousAt.eventually_mem (Ioi_mem_nhds (ha.symm ▸ hy))] with u hh hu
  refine ⟨?_,hu⟩
  change (slide p u).field.eval ((slide p u).xNull (a u),a u)=0
  change (slide p u).R (a u)=0 at hh
  rw [Params.field_nullcline _ hu.ne',hh];rfl

end Chambers.Fence.Two