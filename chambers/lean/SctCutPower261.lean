import DivisorDisk261
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import SctWallCarry261

/-! The positive part of an affine function to a real
    power greater than one is continuously differentiable. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Cut
variable {a : ℝ}
def cut (a x : ℝ) := (max x 0)^a

theorem cut_deriv (h : 1<a) (x : ℝ) : HasDerivAt (cut a) (a*cut (a-1) x) x := by
  have ha := (zero_lt_one.trans h).ne'
  have hb := (sub_pos.mpr h).ne'
  have h₁ (x : ℝ) (hx : 0≤x) : HasDerivWithinAt (cut a) (a*cut (a-1) x) (Ici 0) x := by
    rw [cut,max_eq_left hx]
    apply (Real.hasDerivAt_rpow_const (.inr h.le)).hasDerivWithinAt.congr
    · intro y hy; exact congrArg (·^a) (max_eq_left hy)
    exact congrArg (·^a) (max_eq_left hx)
  have h₂ (x : ℝ) (hx : x≤0) : HasDerivWithinAt (cut a) (a*cut (a-1) x) (Iic 0) x := by
    rw [cut,max_eq_right hx,Real.zero_rpow hb,mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).hasDerivWithinAt.congr
    · intro y hy; rw [cut,max_eq_right (show y≤0 from hy),Real.zero_rpow ha]
    rw [cut,max_eq_right hx,Real.zero_rpow ha]
  rcases lt_trichotomy x 0 with hx|rfl|hx
  · exact (h₂ x hx.le).hasDerivAt (Iic_mem_nhds hx)
  · exact ((h₁ 0 le_rfl).union (h₂ 0 le_rfl)).hasDerivAt (by simp)
  exact (h₁ x hx.le).hasDerivAt (Ici_mem_nhds hx)

theorem cut_cont (h : 0≤a) : Continuous (cut a) :=
  (Real.continuous_rpow_const h).comp (continuous_id.max continuous_const)

theorem cut_smooth (h : 1<a) : ContDiff ℝ 1 (cut a) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun x=>(cut_deriv h x).differentiableAt,?_⟩
  rw [show deriv (cut a)=fun x=>a*cut (a-1) x from funext fun x=>(cut_deriv h x).deriv]
  exact continuous_const.mul (cut_cont (sub_nonneg.mpr h.le))

theorem cut_id (h : 1<a) (x : ℝ) : x*cut (a-1) x=cut a x := by
  unfold cut
  rcases le_or_gt x 0 with hx|hx
  · rw [max_eq_right hx,Real.zero_rpow (zero_lt_one.trans h).ne',Real.zero_rpow (sub_pos.mpr h).ne',mul_zero]
  rw [max_eq_left hx.le,Real.rpow_sub hx,Real.rpow_one,mul_div_cancel₀ _ hx.ne']

end Chambers.Sct.Cut
