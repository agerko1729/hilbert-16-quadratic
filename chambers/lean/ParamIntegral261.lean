import FourCycles.Multiplier
import Angle261

/-! A local differentiation-under-the-integral lemma. Smoothness
is needed only along one compact parameter interval. -/
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Chambers.Flux

variable {F : Plane × ℝ → ℝ} {u : Plane}

def partialX (F : Plane × ℝ → ℝ) (p : Plane × ℝ) :=
  (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ Plane ℝ)

theorem partial_cont {q : Plane × ℝ} (h : ContDiffAt ℝ 1 F q) :
    ContinuousAt (partialX F) q :=
  (h.continuousAt_fderiv one_ne_zero).clm_comp continuousAt_const

theorem horizontal {x : Plane} {s : ℝ} (h : ContDiffAt ℝ 1 F (x,s)) :
    HasFDerivAt (fun y => F (y,s)) (partialX F (x,s)) x := by
  have he := (hasFDerivAt_id (𝕜:=ℝ) x).prodMk (hasFDerivAt_const (𝕜:=ℝ) s x)
  exact (h.differentiableAt one_ne_zero).hasFDerivAt.comp x he

theorem along_segment {E : Type*} [TopologicalSpace E] {G : Plane × ℝ → E} {u : Plane}
    (hc : ∀ s ∈ Icc (0:ℝ) 1, ContinuousAt G (u,s)) :
    ContinuousOn (fun s => G (u,s)) (uIcc 0 1) := by
  rw [uIcc_of_le zero_le_one]
  exact fun s hs => ((hc s hs).comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

theorem diff (h : ∀ s ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 F (u,s)) :
    HasFDerivAt (fun x => ∫ s in (0:ℝ)..1, F (x,s))
      (∫ s in (0:ℝ)..1, partialX F (u,s)) u := by
  have hcont := along_segment (fun s hs => (h s hs).continuousAt)
  have hpart := along_segment (fun s hs => partial_cont (h s hs))
  have hr : ∃ M : ℝ, ∀ s ∈ Icc (0:ℝ) 1, ‖partialX F (u,s)‖ < M := by
    obtain ⟨r,hr⟩ := (isCompact_uIcc.image_of_continuousOn hpart.norm).bddAbove
    exact ⟨r+1,fun s hs => (hr ⟨s,Icc_subset_uIcc hs,rfl⟩).trans_lt (lt_add_one _)⟩
  obtain ⟨M,hM⟩ := hr
  let S := {x | ∀ s ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 F (x,s) ∧ ‖partialX F (x,s)‖ < M}
  have hS : S ∈ 𝓝 u := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s hs
    exact ((h s hs).eventually (by simp)).and
      ((partial_cont (h s hs)).norm.eventually_lt_const (hM s hs))
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F:=fun x s => F (x,s)) (F':=fun x s => partialX F (x,s)) (bound:=fun _ => M)
    hS ?_ hcont.intervalIntegrable (intervalIntegrable_iff.mp hpart.intervalIntegrable).1 ?_
    intervalIntegrable_const ?_
  · filter_upwards [hS] with x hx
    exact (intervalIntegrable_iff.mp (along_segment (fun s hs => (hx s hs).1.continuousAt)).intervalIntegrable).1
  · exact Eventually.of_forall fun t ht x hx =>
      (hx t (by simpa using uIoc_subset_uIcc ht)).2.le
  · exact Eventually.of_forall fun t ht x hx =>
      horizontal (hx t (by simpa using uIoc_subset_uIcc ht)).1

theorem apply_diff (h : ∀ s ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 F (u,s)) (v : Plane) :
    (∫ s in (0:ℝ)..1, partialX F (u,s)) v = ∫ s in (0:ℝ)..1, partialX F (u,s) v := by
  have hc := along_segment (fun s hs => partial_cont (h s hs))
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  exact ContinuousLinearMap.integral_apply hc.intervalIntegrable.1 v

end Chambers.Flux
