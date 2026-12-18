import CrowdChannel261

/-! A continuous divided difference for a primitive with
a simple stationary point. Only values on the positive
axis are used. -/
open Set Filter MeasureTheory intervalIntegral
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd.Newton
variable {f : ℝ→ℝ} {a b v t : ℝ}

def mix (a v t : ℝ) := (v-a)*t+a
def mean (f : ℝ→ℝ) (a v : ℝ) := ∫ t in (0:ℝ)..1,t*f (mix a v t)
theorem int_eq (f : ℝ→ℝ) (a v : ℝ) : ∫ t in a..v,(t-a)*f t = (v-a)^2*mean f a v := by
  have hh := mul_integral_comp_mul_add (f:=fun t=>(t-a)*f t) (a:=0) (b:=1) (v-a) a
  simp only [mul_zero,zero_add,mul_one,sub_add_cancel,add_sub_cancel_right,mul_assoc,intervalIntegral.integral_const_mul] at hh
  rw [←hh];unfold mean mix;ring
theorem mix_ge (ht : t∈Icc 0 1) (ha : b≤a) (hv : b≤v) : b≤mix a v t := by
  unfold mix;linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr ht.2),mul_nonneg (sub_nonneg.mpr hv) ht.1]
theorem mix_le (ht : t∈Icc 0 1) (ha : a≤b) (hv : v≤b) : mix a v t≤b := by
  unfold mix;linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr ht.2),mul_nonneg (sub_nonneg.mpr hv) ht.1]
theorem mix_pos (ht : t∈Icc 0 1) (ha : 0<a) (hv : 0<v) : 0<mix a v t :=
  (lt_min ha hv).trans_le (mix_ge ht (min_le_left _ _) (min_le_right _ _))
theorem sample (hf : ∀x>0,ContinuousAt f x) (ha : 0<a) (hv : 0<v) :
    ContinuousOn (fun t=>t*f (mix a v t)) (Icc 0 1) := by
  intro t ht
  exact (continuousAt_id.mul ((hf _ (mix_pos ht ha hv)).comp
    (show ContinuousAt (mix a v) t by unfold mix;fun_prop))).continuousWithinAt

theorem continuous_mean (hf : ∀x>0,ContinuousAt f x) (ha : 0<a) (hv : 0<v) :
    ContinuousAt (mean f a) v := by
  let b := min a (v/2)
  have hb : 0<b := lt_min ha (half_pos hv)
  let g := fun x=>f (max b x)
  have hg : Continuous g := continuous_iff_continuousAt.mpr fun x=>
    (hf _ (hb.trans_le (le_max_left _ _))).comp (continuousAt_const.max continuousAt_id)
  have h₁ : Continuous (Function.uncurry (fun x t : ℝ=>t*g (mix a x t))) := by
    unfold Function.uncurry mix;fun_prop
  have hc : Continuous (mean g a) :=
    continuous_parametric_intervalIntegral_of_continuous (μ:=volume) (a₀:=0) h₁ continuous_const
  have he : mean f a =ᶠ[𝓝 v] mean g a := by
    filter_upwards [Ioi_mem_nhds ((min_le_right a (v/2)).trans_lt (half_lt_self hv))] with x hx
    apply integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    change t*f _=t*f (max b _)
    rw [max_eq_right (mix_ge ht (min_le_left _ _) hx.le)]
  exact hc.continuousAt.congr_of_eventuallyEq he
theorem at_center (f : ℝ→ℝ) (a : ℝ) : mean f a a=f a/2 := by
  simp [mean,mix,intervalIntegral.integral_mul_const,integral_id];ring

theorem integrable (hf : ∀x>0,ContinuousAt f x) (ha : 0<a) (hv : 0<v) :
    IntervalIntegrable f volume a v := by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  exact (hf t ((lt_min ha hv).trans_le ht.1)).continuousWithinAt

theorem diff_int (hf : ∀x>0,ContinuousAt f x) (ha : 0<a) (hv : 0<v) :
    HasDerivAt (fun z=>∫t in a..z,f t) (f v) v := by
  apply integral_hasDerivAt_right (integrable hf ha hv) _ (hf v hv)
  exact (show ContinuousOn f (Ioi 0) from fun t ht=>(hf _ ht).continuousWithinAt).stronglyMeasurableAtFilter
    isOpen_Ioi v hv

theorem product_center (hf : ContinuousAt f a) :
    HasDerivAt (fun v=>(v-a)*f v) (f a) a := by
  rw [hasDerivAt_iff_tendsto_slope]
  apply (hf.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hn : x-a≠0 := sub_ne_zero.mpr hx
  simp [slope,hn,smul_eq_mul]

end Chambers.Fence.Crowd.Newton
