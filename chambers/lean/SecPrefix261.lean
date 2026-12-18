import Variation261
import Exit261

/-! Rotate the basepoint of a closed orbit to a point
where the integrated divergence is maximal. When the
multiplier is at most one, every prefix of the period
then has nonpositive integrated divergence. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Return
variable {g : ℝ → ℝ} {T : ℝ}

theorem duration_shift (hc : Continuous g) (x y : ℝ) :
    duration (fun t => g (t+x)) y=duration g (x+y)-duration g x := by
  unfold duration
  rw [intervalIntegral.integral_comp_add_right g,zero_add,add_comm y]
  have he := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ:=MeasureTheory.volume) 0 x) (hc.intervalIntegrable x (x+y))
  linarith only [he]

theorem duration_period (hc : Continuous g) (hp : Periodic g T) (x : ℝ) :
    duration g (x+T)=duration g x+duration g T := by
  have he := duration_shift hc T x
  rw [show (fun t => g (t+T))=g from funext hp,add_comm T] at he
  linarith only [he]

theorem prefix_start (hc : Continuous g) (hp : Periodic g T) (ht : 0<T)
    (he : duration g T≤0) : ∃ a, ∀ t∈Icc 0 T, duration (fun u => g (u+a)) t≤0 := by
  have hd : Continuous (duration g) := continuous_iff_continuousAt.mpr fun t => (duration_deriv hc t).continuousAt
  obtain ⟨a,ha,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.le) hd.continuousOn
  have hmax (t) (ht : t∈Icc 0 T) : duration g t≤duration g a := hm ht
  refine ⟨a,fun t h => ?_⟩
  rw [duration_shift hc,sub_nonpos]
  rcases le_total (a+t) T with hh|hh
  · exact hmax _ ⟨add_nonneg ha.1 h.1,hh⟩
  have hw := hmax (a+t-T) ⟨sub_nonneg.mpr hh,by linarith only [h.2,ha.2]⟩
  have hv := duration_period hc hp (a+t-T)
  rw [sub_add_cancel] at hv
  linarith only [hw,hv,he]

theorem nonexpanding {f : Coeff} {z : ℝ → Space} (hz : ClosedOrbit f z T)
    (he : growth f z T ≤ 1) : ∃ x, ClosedOrbit f x T ∧ ∀ t∈Icc 0 T, duration (divS f ∘ x) t≤0 := by
  have hc := (smooth_divS f).comp hz.toTrajectory.cont
  have hp : Periodic (divS f ∘ z) T := fun t => congrArg (divS f) (hz.periodic t)
  have hd := Real.exp_le_one_iff.mp he
  obtain ⟨a,ha⟩ := prefix_start hc hp hz.pos hd
  exact ⟨_,hz.shift a,ha⟩

theorem duration_lower (hc : Continuous g) {a b m : ℝ} (hab : a≤b) (he : ∀ t∈Icc a b, m≤g t) :
    m*(b-a)≤duration g b-duration g a := by
  let j := fun t => duration g t - m*t
  have hd (t) : HasDerivAt j (g t-m) t := by
    simpa [j] using (duration_deriv hc t).fun_sub ((hasDerivAt_id' t).const_mul m)
  have hm : MonotoneOn j (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    intro t ht;rw [(hd t).deriv];exact sub_nonneg.mpr (he _ (interior_subset ht))
  have ht := hm ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab
  unfold j at ht
  linarith only [ht]

end Chambers.Return
