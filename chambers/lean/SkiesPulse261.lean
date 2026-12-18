import SkiesClock261

/-! A capped scalar return certificate. Its value tends to zero
at either pole, even with no bound on the transversal coordinate. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Trine.Data
open Chambers.Affine Chart Wheel
variable (w : Data)

private theorem dcap (x : ℝ) : HasDerivAt (fun s : ℝ => (max s 0)^2) (2*max x 0) x := by
  have ha (s : ℝ) : HasDerivAt (fun u : ℝ => u^2) (2*s) s := by
    exact ((hasDerivAt_id' s).pow 2).congr_deriv (by simp)
  rcases lt_trichotomy x 0 with hx|rfl|hx
  · rw [max_eq_right hx.le,mul_zero]
    exact (hasDerivAt_const _ (0:ℝ)).congr_of_eventuallyEq
      ((gt_mem_nhds hx).mono fun t ht => by simp [max_eq_right ht.le])
  · simp only [max_self,mul_zero]
    have h₁ : HasDerivWithinAt (fun s : ℝ => (max s 0)^2) 0 (Iic 0) 0 :=
      (hasDerivAt_const _ (0:ℝ)).hasDerivWithinAt.congr
        (fun t ht => by simp [max_eq_right (show t ≤ 0 from ht)]) (by simp)
    have h₂ : HasDerivWithinAt (fun s : ℝ => (max s 0)^2) 0 (Ici 0) 0 := by
      have hv := ha 0
      rw [mul_zero] at hv
      exact hv.hasDerivWithinAt.congr
        (fun t ht => by simp [max_eq_left (show 0 ≤ t from ht)]) (by simp)
    exact hasDerivWithinAt_univ.mp ((Iic_union_Ici (a:=(0:ℝ))) ▸ h₁.union h₂)
  rw [max_eq_left hx.le]
  exact (ha x).congr_of_eventuallyEq ((lt_mem_nhds hx).mono fun t ht => by simp [max_eq_left ht.le])

def pulse (q : Space) := (max (w.W q+1) 0)^2 * Real.exp (-2*(w.W q+w.primitive (Z q)))
def weight (x : ℝ) := |x|^(-2*(w.g 0/(w.B*w.C))) *
  |x+w.B|^(-2*(w.g (-w.B)/(w.B*(w.B-w.C)))) * |x+w.C|^(-2*(w.g (-w.C)/(w.C*(w.C-w.B))))

namespace Roots
variable {w} (h : w.Roots) {t : ℝ} {q : Space} {z : ℝ → Space}
include h

theorem dprim (hz : w.Zone t) : HasDerivAt w.primitive (w.g t/(t*w.S t)) t := by
  obtain ⟨hs,_,ht⟩ := h.factors hz
  have hB := left_ne_zero_of_mul hs.ne'
  have hC := right_ne_zero_of_mul hs.ne'
  have ha := (Real.hasDerivAt_log ht).const_mul (w.g 0/(w.B*w.C))
  have hb := (((hasDerivAt_id' t).add_const w.B).log hB).const_mul (w.g (-w.B)/(w.B*(w.B-w.C)))
  have hc := (((hasDerivAt_id' t).add_const w.C).log hC).const_mul (w.g (-w.C)/(w.C*(w.C-w.B)))
  apply ((ha.add hb).add hc).congr_deriv
  unfold S g
  field_simp [ht,h.posB.ne',h.hC.ne',sub_ne_zero.mpr h.hB.ne,sub_ne_zero.mpr h.hB.ne'];ring


theorem dPulse (hz : Trajectory w.f z) (hy : y (z t) ≠ 0) (hv : w.Zone (Z (z t))) :
    HasDerivAt (w.pulse ∘ z) (2*Real.exp (-2*(w.W (z t)+w.primitive (Z (z t))))*
      max (w.W (z t)+1) 0 * y (z t)*w.W (z t)^2*(w.phase-w.α (Z (z t))*(w.W (z t)+1))) t := by
  obtain ⟨hs,_,hn⟩ := h.factors hv
  have ha := h.dw (hz.ode t) hy hs.ne'
  have hb := (h.dprim hv).comp t (h.dz (hz.ode t) hy)
  apply (((dcap _).comp t (ha.add_const 1)).mul (((ha.add hb).const_mul (-2)).exp)).congr_deriv
  simp only [Pi.add_apply,comp_apply]
  rcases le_total (w.W (z t)+1) 0 with ht|ht
  · rw [max_eq_right ht];ring
  have he : w.U₂ (Z (z t)) = w.α (Z (z t))+w.g (Z (z t))-w.phase := by
    unfold U₂ α S g phase tilt₀ m N;ring
  rw [max_eq_left ht,he,show X (z t)=w.W (z t)*w.S (Z (z t)) from (div_mul_cancel₀ _ hs.ne').symm]
  field_simp [hs.ne'];ring

theorem limit_weight (ht : t=0 ∨ t= -w.B) : ContinuousAt w.weight t ∧ w.weight t=0 := by
  have ha : 0 < -2*(w.g 0/(w.B*w.C)) := by
    apply mul_pos_of_neg_of_neg (by norm_num)
    unfold g
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h.posK (sub_neg.mpr h.v))
      (by simpa using h.posA)) (mul_pos h.posB h.hC)
  have hb : 0 < -2*(w.g (-w.B)/(w.B*(w.B-w.C))) := by
    apply mul_pos_of_neg_of_neg (by norm_num)
    unfold g
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg h.posK (sub_neg.mpr ((neg_neg_of_pos h.posB).trans h.v)))
      (by linarith only [h.hA])) (mul_pos h.posB (sub_pos.mpr h.hB))
  have hc : |t+w.C| ≠ 0 := by
    apply abs_ne_zero.mpr
    rcases ht with rfl|rfl
    · exact (add_pos_of_nonneg_of_pos le_rfl h.hC).ne'
    exact (show -w.B+w.C < 0 by linarith only [h.hB]).ne
  constructor
  · exact ((continuousAt_id.abs.rpow_const (.inr ha.le)).mul
      ((continuousAt_id.add continuousAt_const).abs.rpow_const (.inr hb.le))).mul
      ((continuousAt_id.add continuousAt_const).abs.rpow_const (.inl hc))
  rcases ht with rfl|rfl
  · rw [weight,abs_zero,Real.zero_rpow ha.ne',zero_mul,zero_mul]
  rw [weight,neg_add_cancel,abs_zero,Real.zero_rpow hb.ne',mul_zero,zero_mul]

theorem bound_pulse (hv : w.Zone (Z q)) : 0 ≤ w.pulse q ∧ w.pulse q ≤ w.weight (Z q) := by
  obtain ⟨hs,_,hn⟩ := h.factors hv
  have he : w.weight (Z q) = Real.exp (-2*w.primitive (Z q)) := by
    rw [weight,Real.rpow_def_of_pos (abs_pos.mpr hn),
      Real.rpow_def_of_pos (abs_pos.mpr (left_ne_zero_of_mul hs.ne')),
      Real.rpow_def_of_pos (abs_pos.mpr (right_ne_zero_of_mul hs.ne')),
      ←Real.exp_add,←Real.exp_add]
    simp only [Real.log_abs,primitive]
    congr 1;ring
  have hm : max (w.W q+1) 0 ≤ Real.exp (w.W q) := max_le (Real.add_one_le_exp _) (Real.exp_pos _).le
  unfold pulse
  refine ⟨by positivity,?_⟩
  rw [he,show -2*(w.W q+w.primitive (Z q)) = -2*w.primitive (Z q)-(w.W q+w.W q) by ring,
    Real.exp_sub,Real.exp_add,←pow_two,←mul_div_assoc,div_le_iff₀ (sq_pos_of_pos (Real.exp_pos _))]
  rw [mul_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_max_right _ _) hm 2) (Real.exp_pos _).le

end Roots
end Chambers.Trine.Data
