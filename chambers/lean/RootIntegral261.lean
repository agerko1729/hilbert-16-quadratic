import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Local smoothness of a parameter integral over a compact segment.
The hypotheses need hold only along the segment over the base point. -/
open Set Function Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace Chambers.RootsChart
variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {f : X × ℝ → V} {x : X}
local notation "J" => Icc (0:ℝ) 1

def integral (f : X × ℝ → V) (x : X) := ∫ t in (0:ℝ)..1, f (x,t)
def partialD (f : X × ℝ → V) (z : X × ℝ) :=
  (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ X ℝ)

omit [NormedSpace ℝ X] [NormedSpace ℝ V] in
theorem integrate (h : ∀ t ∈ J, ContinuousAt f (x,t)) :
    IntervalIntegrable (fun t => f (x,t)) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  exact fun t ht => ((h _ ht).comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

theorem uniform {k : ℕ} (h : ∀ t ∈ J, ContDiffAt ℝ k f (x,t)) :
    ∀ᶠ y in 𝓝 x, ∀ t ∈ J, ContDiffAt ℝ k f (y,t) := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t ht
  exact (h _ ht).eventually (by simp)

omit [NormedSpace ℝ X] [NormedSpace ℝ V] in
theorem bounded (h : ∀ t ∈ J, ContinuousAt f (x,t)) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝 x, ∀ t ∈ J, ‖f (y,t)‖ ≤ C := by
  have hh : ContinuousOn (fun t => ‖f (x,t)‖) J := fun t ht =>
    ((h _ ht).comp (continuousAt_const.prodMk continuousAt_id)).norm.continuousWithinAt
  obtain ⟨r,_,hr⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hh
  refine ⟨‖f (x,r)‖+1,?_⟩
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t ht
  have hp : ‖f (x,t)‖ < ‖f (x,r)‖+1 := (hr ht).trans_lt (lt_add_one _)
  exact ((h _ ht).norm.eventually_lt_const hp).mono fun _ hz => hz.le

theorem continuous_int (h : ∀ t ∈ J, ContDiffAt ℝ 0 f (x,t)) :
    ContinuousAt (integral f) x := by
  obtain ⟨C,hC⟩ := bounded (fun t ht => (h _ ht).continuousAt)
  have ha := uniform (k:=0) h
  apply intervalIntegral.continuousAt_of_dominated_interval (bound:=fun _ => C)
  · filter_upwards [ha] with y hy
    exact (intervalIntegrable_iff.mp (integrate (fun _ ht => (hy _ ht).continuousAt))).1
  · filter_upwards [hC] with y hy
    exact Eventually.of_forall fun t ht => hy _ (by simpa using uIoc_subset_uIcc ht)
  · exact intervalIntegrable_const
  exact Eventually.of_forall fun t ht => ((h t (by simpa using uIoc_subset_uIcc ht)).continuousAt.comp (f:=fun x => (x,t))
    (continuousAt_id.prodMk continuousAt_const))

theorem partial_smooth {k : ℕ} {z : X × ℝ} (h : ContDiffAt ℝ (k+1) f z) :
    ContDiffAt ℝ k (partialD f) z :=
  h.fderiv_right_succ.clm_comp contDiffAt_const

theorem partial_rate {t : ℝ} (h : DifferentiableAt ℝ f (x,t)) :
    HasFDerivAt (fun y => f (y,t)) (partialD f (x,t)) x := by
  have he : HasFDerivAt (fun y : X => (y,t)) (ContinuousLinearMap.inl ℝ X ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const _ _)
  exact h.hasFDerivAt.comp x he

theorem derivative_int (h : ∀ t ∈ J, ContDiffAt ℝ 1 f (x,t)) :
    HasFDerivAt (integral f) (integral (partialD f) x) x := by
  have hd (t) (ht : t ∈ J) : ContinuousAt (partialD f) (x,t) :=
    (partial_smooth (k:=0) (by simpa using h t ht)).continuousAt
  have ha := uniform (k:=1) h
  obtain ⟨C,hC⟩ := bounded hd
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (F':=fun y t => partialD f (y,t))
    (bound:=fun _ => C) (ha.and hC)
  · filter_upwards [ha] with y hy
    exact (intervalIntegrable_iff.mp (integrate (fun _ ht => (hy _ ht).continuousAt))).1
  · exact integrate fun t ht => (h t ht).continuousAt
  · exact (intervalIntegrable_iff.mp (integrate hd)).1
  · exact Eventually.of_forall fun t ht y hy => hy.2 _ (by simpa using uIoc_subset_uIcc ht)
  · exact intervalIntegrable_const
  exact Eventually.of_forall fun t ht y hy =>
    partial_rate ((hy.1 t (by simpa using uIoc_subset_uIcc ht)).differentiableAt one_ne_zero)

theorem smooth_int {k : ℕ} (h : ∀ t ∈ J, ContDiffAt ℝ k f (x,t)) :
    ContDiffAt ℝ k (integral f) x := by
  induction k generalizing V with
  | zero =>
    apply contDiffAt_zero.mpr
    exact ⟨_,uniform h,fun _ hy => (continuous_int hy).continuousWithinAt⟩
  | succ k ih =>
    simp only [Nat.cast_succ] at h ⊢
    apply contDiffAt_succ_iff_hasFDerivAt.mpr
    have hf : ∀ t ∈ J, ContDiffAt ℝ 1 f (x,t) := fun t ht => (h _ ht).of_le (by simp)
    refine ⟨integral (partialD f),⟨_,uniform (k:=1) hf,fun _ hy => derivative_int hy⟩,?_⟩
    exact ih (fun t ht => partial_smooth (h _ ht))

end Chambers.RootsChart
