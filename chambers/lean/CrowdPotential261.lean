import CrowdNewton261
import CrowdStop261

/-! The restoring potential and signed square-root
coordinate, including its derivative at the centre. -/
open Set Filter intervalIntegral
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
variable {w : Binest.Data} {v : ℝ}

def power (w : Binest.Data) (v : ℝ) := v^(1-w.q)
def density (w : Binest.Data) (v : ℝ) := w.q*(1+w.B/v)/(power w v)^2
def well (w : Binest.Data) (v : ℝ) := (w.X-v)*(-w.Y-v)*density w v
def lip (w : Binest.Data) (v : ℝ) := (v-w.A)*(-w.Y-v)*density w v
def spring (w : Binest.Data) (v : ℝ) := (v-w.A)*well w v
def energy (w : Binest.Data) (v : ℝ) := ∫s in w.A..v,spring w s
def size (w : Binest.Data) (v : ℝ) := Real.sqrt (Newton.mean (well w) w.A v)
def profile (w : Binest.Data) (v : ℝ) := (v-w.A)*size w v
def steep (w : Binest.Data) (v : ℝ) := well w v/(2*size w v)
def tail (w : Binest.Data) (v : ℝ) := Newton.mean (lip w) w.X v

theorem power_pos (w : Binest.Data) (hv : 0<v) : 0<power w v := Real.rpow_pos_of_pos hv _
theorem power_cont (w : Binest.Data) (hv : 0<v) : ContinuousAt (power w) v :=
  continuousAt_id.rpow_const (.inl hv.ne')
theorem density_cont (w : Binest.Data) (hv : 0<v) : ContinuousAt (density w) v :=
  (continuousAt_const.mul (continuousAt_const.add (continuousAt_const.div continuousAt_id hv.ne'))).div
    ((power_cont w hv).pow 2) (pow_ne_zero _ (power_pos w hv).ne')
theorem well_cont (w : Binest.Data) (v : ℝ) (hv : 0<v) : ContinuousAt (well w) v :=
  ((continuousAt_const.sub continuousAt_id).mul (continuousAt_const.sub continuousAt_id)).mul (density_cont w hv)
theorem lip_cont (w : Binest.Data) (v : ℝ) (hv : 0<v) : ContinuousAt (lip w) v :=
  ((continuousAt_id.sub continuousAt_const).mul (continuousAt_const.sub continuousAt_id)).mul (density_cont w hv)
theorem spring_cont (w : Binest.Data) (v : ℝ) (hv : 0<v) : ContinuousAt (spring w) v :=
  (continuousAt_id.sub continuousAt_const).mul (well_cont w v hv)
theorem opposite (w : Binest.Data) (v : ℝ) : spring w v= -(v-w.X)*lip w v := by unfold spring well lip;ring
theorem join_R (w : Binest.Data) (hv : 0<v) : v*R w v=spring w v*(power w v)^2 := by
  unfold R spring well density;field_simp [(power_pos w hv).ne']
@[simp] theorem base_profile (w : Binest.Data) : profile w w.A=0 := by simp [profile]

namespace Roots
variable (h : Roots w)
include h
theorem density (hv : 0<v) : 0<Crowd.density w v :=
  div_pos (mul_pos h.lo (add_pos zero_lt_one (div_pos h.B hv))) (sq_pos_of_pos (power_pos w hv))
theorem well (hv : v∈Ioo 0 w.X) : 0<Crowd.well w v :=
  mul_pos (mul_pos (sub_pos.mpr hv.2) (sub_pos.mpr (hv.2.trans h.xy))) (h.density hv.1)
theorem lip (hv : v∈Ioc w.A w.X) : 0<Crowd.lip w v :=
  mul_pos (mul_pos (sub_pos.mpr hv.1) (sub_pos.mpr (hv.2.trans_lt h.xy))) (h.density (h.A.trans hv.1))
theorem mid : w.A∈Ioo 0 w.X := ⟨h.A,h.ax⟩
theorem average (hv : v∈Ioc 0 w.X) : 0<Newton.mean (Crowd.well w) w.A v := by
  apply integral_pos zero_lt_one (Newton.sample (well_cont w) h.A hv.1)
  · intro s hs
    have hz := Newton.mix_pos (Ioc_subset_Icc_self hs) h.A hv.1
    have hu := Newton.mix_le (Ioc_subset_Icc_self hs) h.ax.le hv.2
    exact mul_nonneg hs.1.le (mul_nonneg (mul_nonneg (sub_nonneg.mpr hu)
      (sub_pos.mpr (hu.trans_lt h.xy)).le) (h.density hz).le)
  refine ⟨1/2,by norm_num,mul_pos (by norm_num) (h.well ?_)⟩
  unfold Newton.mix;constructor <;> linarith only [hv.1,h.A,h.ax,hv.2]
theorem size_pos (hv : v∈Ioc 0 w.X) : 0<size w v := Real.sqrt_pos.mpr (h.average hv)
theorem size_cont (hv : 0<v) : ContinuousAt (size w) v :=
  (Newton.continuous_mean (well_cont w) h.A hv).sqrt
theorem profile_cont (hv : 0<v) : ContinuousAt (profile w) v :=
  (continuousAt_id.sub continuousAt_const).mul (h.size_cont hv)
theorem square (hv : v∈Ioc 0 w.X) : profile w v ^ 2=energy w v := by
  rw [profile,mul_pow,size,Real.sq_sqrt (h.average hv).le]
  exact (Newton.int_eq _ _ _).symm
theorem energy_d (hv : 0<v) : HasDerivAt (energy w) (spring w v) v := Newton.diff_int (spring_cont w) h.A hv
theorem balance (hv : v∈Ioo 0 w.X) : 2*profile w v*steep w v=spring w v := by
  unfold profile steep spring;field_simp [(h.size_pos (Ioo_subset_Ioc_self hv)).ne']
theorem steep_pos (hv : v∈Ioo 0 w.X) : 0<steep w v :=
  div_pos (h.well hv) (mul_pos (by norm_num) (h.size_pos (Ioo_subset_Ioc_self hv)))
theorem steep_cont (hv : v∈Ioo 0 w.X) : ContinuousAt (steep w) v :=
  (well_cont w _ hv.1).div (continuousAt_const.mul (h.size_cont hv.1))
    (mul_ne_zero (by norm_num) (h.size_pos (Ioo_subset_Ioc_self hv)).ne')

theorem profile_d (hv : v∈Ioo 0 w.X) : HasDerivAt (profile w) (steep w v) v := by
  have hp := h.size_pos (Ioo_subset_Ioc_self hv)
  by_cases he : v=w.A
  · subst v
    have ht : HasDerivAt (profile w) (size w w.A) w.A := Newton.product_center (h.size_cont h.A)
    refine ht.congr_deriv ?_
    rw [steep,eq_div_iff (mul_pos (by norm_num) hp).ne',show size w w.A*(2*size w w.A)=2*size w w.A^2 by ring,
      size,Real.sq_sqrt (h.average (Ioo_subset_Ioc_self hv)).le,Newton.at_center];ring
  have hh : profile w v≠0 := mul_ne_zero (sub_ne_zero.mpr he) hp.ne'
  have hsq : (fun t=>profile w t^2) =ᶠ[𝓝 v] energy w :=
    (show ∀ᶠ t in 𝓝 v,t∈Ioo 0 w.X from isOpen_Ioo.mem_nhds hv).mono (fun _ ht=>h.square (Ioo_subset_Ioc_self ht))
  have hd : DifferentiableAt ℝ (profile w) v := by
    have hg := (h.energy_d hv.1).differentiableAt.sqrt (by rw [←h.square (Ioo_subset_Ioc_self hv)];exact pow_ne_zero _ hh)
    rcases lt_or_gt_of_ne hh with hn|hn
    · apply hg.fun_neg.congr_of_eventuallyEq
      filter_upwards [hsq,(h.profile_cont hv.1).eventually_mem (Iio_mem_nhds hn)] with t ht ht'
      rw [←ht,Real.sqrt_sq_eq_abs,abs_of_neg ht',neg_neg]
    apply hg.congr_of_eventuallyEq
    filter_upwards [hsq,(h.profile_cont hv.1).eventually_mem (Ioi_mem_nhds hn)] with t ht ht'
    rw [←ht,Real.sqrt_sq ht'.le]
  have he' := (hd.hasDerivAt.fun_pow 2).unique ((h.energy_d hv.1).congr_of_eventuallyEq hsq)
  refine hd.hasDerivAt.congr_deriv ?_
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℝ)≠0) hh)
  rw [h.balance hv]
  simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one] using he'

theorem increase : StrictMonoOn (profile w) (Ioc 0 w.X) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc _ _) (fun _ hv=>(h.profile_cont hv.1).continuousWithinAt)
  rw [interior_Ioc]
  intro v hv;rw [(h.profile_d hv).deriv];exact h.steep_pos hv
theorem bound : 0<profile w w.X := mul_pos (sub_pos.mpr h.ax) (h.size_pos ⟨h.X,le_rfl⟩)
theorem tail_eq (hv : 0<v) : energy w w.X-energy w v=(w.X-v)^2*tail w v := by
  unfold energy
  have ha := integral_add_adjacent_intervals (Newton.integrable (spring_cont w) h.A h.X)
    (Newton.integrable (spring_cont w) h.X hv)
  have h₁ : ∫t in w.X..v,spring w t= -((v-w.X)^2*tail w v) := by
    simp_rw [opposite,neg_mul,integral_neg,Newton.int_eq];rfl
  rw [h₁] at ha
  linarith only [ha]
end Roots
end Chambers.Fence.Crowd
