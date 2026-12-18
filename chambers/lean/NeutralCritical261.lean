import Field261
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Along an analytic, transverse unfolding the parameter
of a multiple zero is locally isolated. Even a constant
implicit graph has just one critical value. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Unfold

theorem critical {g : ℝ → ℝ} {x : ℝ} (h : AnalyticAt ℝ g x) :
    ∀ᶠ y in 𝓝 x, deriv g y=0 → g y=g x := by
  rcases h.deriv.eventually_eq_zero_or_eventually_ne_zero with he|he
  · obtain ⟨a,b,hx,hh⟩ := mem_nhds_iff_exists_Ioo_subset.mp (he.and h.eventually_analyticAt)
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy _
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun _ h => (hh h).2.differentiableAt.differentiableWithinAt) (fun _ h => (hh h).1) hy hx
  filter_upwards [eventually_nhdsWithin_iff.mp he] with y hy hd
  by_cases hh : y=x
  · rw [hh]
  exact (hy hh hd).elim

theorem only_zero {D : Plane → ℝ} (h : AnalyticAt ℝ D (0,0)) (hz : D (0,0)=0)
    (hn : fderiv ℝ D (0,0) (0,1) ≠ 0) :
    ∀ᶠ p in 𝓝 (0,0), D p=0 → deriv (fun r => D (r,p.2)) p.1=0 → p.2=0 := by
  have hc : ContDiffAt ℝ ⊤ D (0,0) := h.contDiffAt
  have hi : ((fderiv ℝ D (0,0)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hn),?_⟩
    ext;simp
  have htop : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  let g := hc.implicitFunction htop hi
  have hg : g 0=0 := hc.implicitFunction_apply_self htop hi
  have ha : AnalyticAt ℝ g 0 := (hc.contDiffAt_implicitFunction htop hi).analyticAt
  have he : ∀ᶠ r in 𝓝 (0:ℝ), D (r,g r)=D (0,0) := hc.eventually_apply_implicitFunction htop hi
  have hh := (continuous_fst.tendsto ((0,0):Plane)).eventually
    ((ha.eventually_analyticAt.and (critical ha)).and (eventually_eventually_nhds.mpr he))
  have hcont : ContinuousAt (fun p => fderiv ℝ D p (0,1)) (0,0) :=
    (hc.continuousAt_fderiv htop).clm_apply continuousAt_const
  filter_upwards [hc.eventually_apply_eq_iff_implicitFunction htop hi,h.eventually_analyticAt,hh,
    hcont.eventually_ne hn] with p he hD hh hne h₁ h₂
  obtain ⟨x,t⟩ := p
  have he : g x=t := he.mp (h₁.trans hz.symm)
  subst t
  have hd := hD.differentiableAt.hasFDerivAt
  have hxa : HasDerivAt (fun t => (t,g x)) (1,0) x :=
    (hasDerivAt_id' x).prodMk (hasDerivAt_const x (g x))
  have hxb : HasDerivAt (fun t => (t,g t)) (1,deriv g x) x :=
    (hasDerivAt_id' x).prodMk hh.1.1.differentiableAt.hasDerivAt
  have hdx := hd.comp_hasDerivAt x hxa
  have hdy := hd.comp_hasDerivAt x hxb
  have h₃ : fderiv ℝ D (x,g x) (1,0)=0 := hdx.deriv.symm.trans h₂
  have h₄ : fderiv ℝ D (x,g x) (1,deriv g x)=0 :=
    hdy.unique ((hasDerivAt_const x (D (0,0))).congr_of_eventuallyEq hh.2)
  rw [show ((1,deriv g x):Plane)=(1,0)+deriv g x • (0,1) by simp,
    map_add,map_smul,h₃,zero_add,smul_eq_mul] at h₄
  exact (hh.1.2 ((mul_eq_zero.mp h₄).resolve_right hne)).trans hg

end Chambers.Unfold
