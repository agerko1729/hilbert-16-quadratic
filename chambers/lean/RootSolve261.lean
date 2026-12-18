import Germ261
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A simultaneous solution of the prescribed return equations,
fixing fields which already solve them. -/
open Function Filter Set
open scoped Topology
noncomputable section
namespace Chambers.RootsChart
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

theorem solve {H : X × Y → Z} {x : X} (h : ContDiffAt ℝ 1 H (x,0)) (h₀ : H (x,0)=0)
    (hr : Surjective (fderiv ℝ (fun z => H (z,0)) x)) :
    ∃ lift : X × Y → X, lift (x,0)=x ∧ ContDiffAt ℝ 1 lift (x,0) ∧
      ∀ᶠ v in 𝓝 (x,0), H (lift v,v.2)=0 ∧ (H v=0 → lift v=v.1) := by
  let D := fderiv ℝ (fun z => H (z,0)) x
  obtain ⟨A,hA⟩ := D.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hr)
  let B : Z →L[ℝ] X := LinearMap.toContinuousLinearMap A
  have hb (z : Z) : D (B z) = z := DFunLike.congr_fun hA z
  let g := fun v : (X × Y) × Z => (v.1.1 + B v.2,v.1.2)
  let u : (X × Y) × Z := ((x,0),0)
  have he : g u = (x,0) := by simp [g,u]
  have hg : ContDiff ℝ 1 g := by unfold g; fun_prop
  have hh : ContDiffAt ℝ 1 (H ∘ g) u := by rw [←he] at h; exact h.comp _ hg.contDiffAt
  have heq : (fderiv ℝ (H ∘ g) u).comp (ContinuousLinearMap.inr ℝ (X × Y) Z) =
      ContinuousLinearMap.id ℝ Z := by
    have hd : HasFDerivAt (fun z => H (z,0)) D x :=
      ((h.comp (f:=fun z => (z,(0:Y))) x (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt one_ne_zero).hasFDerivAt
    have hd' := hd
    rw [show x=x+B 0 by simp] at hd'
    have h₁ := hd'.comp 0 (B.hasFDerivAt.const_add x)
    have h₂ := (hh.differentiableAt one_ne_zero).hasFDerivAt.comp (0:Z)
      ((hasFDerivAt_const (𝕜:=ℝ) (x,(0:Y)) (0:Z)).prodMk (hasFDerivAt_id (𝕜:=ℝ) (0:Z)))
    apply ContinuousLinearMap.ext
    intro z
    have he := DFunLike.congr_fun (h₂.unique h₁) z
    change fderiv ℝ (H ∘ g) u (0,z) = D (B z) at he
    exact he.trans (hb z)
  have hi : ((fderiv ℝ (H ∘ g) u).comp (ContinuousLinearMap.inr ℝ (X × Y) Z)).IsInvertible := by
    rw [heq]
    exact ⟨ContinuousLinearEquiv.refl ℝ Z,rfl⟩
  let c := hh.implicitFunction one_ne_zero hi
  have hc : ContDiffAt ℝ 1 c (x,0) := hh.contDiffAt_implicitFunction one_ne_zero hi
  have hc₀ : c (x,0) = 0 := hh.implicitFunction_apply_self one_ne_zero hi
  let lift := fun v : X × Y => v.1 + B (c v)
  have hct : Tendsto (fun v : X × Y => (v,(0:Z))) (𝓝 (x,0)) (𝓝 u) :=
    (continuous_id.prodMk continuous_const).tendsto _
  refine ⟨lift,by simp [lift,hc₀],contDiffAt_fst.add (B.contDiff.contDiffAt.comp _ hc),?_⟩
  filter_upwards [hh.eventually_apply_implicitFunction one_ne_zero hi,
    hct.eventually (hh.eventually_apply_eq_iff_implicitFunction one_ne_zero hi)] with v hv hv'
  change H (lift v,v.2) = H (g u) at hv
  change H (g (v,0)) = H (g u) ↔ _ at hv'
  rw [he,h₀] at hv hv'
  refine ⟨hv,fun h => ?_⟩
  have hz : c v = 0 := hv'.mp (by simpa [g] using h)
  simp [lift,hz]

end Chambers.RootsChart
