import AscendFour261
import WheelSource261

/-! Exclusion of an arbitrary hyperbolic source from
the forward limit of a nonstationary trajectory. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Spring
open Chambers.Affine Lift Limit
variable {f : Coeff} {z : ℝ → Space} {p q : Plane}

open Collar in
theorem repels (hd : 0 < det f p) (ht : 0 < tr f p) (hv : vel f p = 0)
    (hn : q ≠ 0) (hr : energy f p q ≤ radius f p) : 0 < metric f p q (vel f (p+q)) := by
  have hs := sq_pos hn
  have h₁ := (lower f p q).trans hr
  have h₂ := (le_div_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one (c_nonneg f p))).mp h₁
  have h₃ : C f p * Affine.sq q < (tr f p*det f p)^2 := by
    apply (mul_lt_mul_iff_right₀ hd).mp
    nlinarith only [h₂,mul_pos hd hs]
  have h₄ := mul_lt_mul_of_pos_right h₃ (sq_pos_of_pos hs)
  have he : vel f (p+q) = act (jac f p) q + hom f q 0 := by simpa [hv] using expansion f p q
  have hl : metric f p q (act (jac f p) q) = tr f p * det f p * Affine.sq q := by
    simpa [metric,trace_jac,determinant_jac] using Collar.linear (jac f p) q
  rw [he,add_right,hl]
  have hp : 0 < tr f p * det f p * Affine.sq q := mul_pos (mul_pos ht hd) hs
  by_contra! hj
  have hk : tr f p * det f p * Affine.sq q ≤ -(metric f p q (hom f q 0)) := by linarith only [hj]
  nlinarith only [h₄,estimate f p q,pow_le_pow_left₀ hp.le hk 2]

theorem energy_floor (hs : vel f p = 0 ∧ 0 < det f p ∧ 0 < tr f p) (hz : Trajectory f z) (hw : 0 < (z 0).2) :
    ∃ d > 0, d=min (Collar.radius f p) (Collar.energy f p (affine (z 0)-p)) ∧ ∀ t ≥ (0:ℝ), d ≤ Collar.energy f p (affine (z t)-p) := by
  have h₀ (t : ℝ) : affine (z t)-p ≠ 0 :=
    fun he => hz.affine_moving (hz.height_pos hw t).ne' ((sub_eq_zero.mp he).symm ▸ hs.1)
  have hpos := (mul_pos hs.2.1 (sq_pos (h₀ 0))).trans_le (Collar.lower f p _)
  let d := min (Collar.radius f p) (Collar.energy f p (affine (z 0)-p))
  let v := fun t => Collar.energy f p (affine (z t)-p) - d
  have hd (t) : HasDerivAt v (2*(z t).2*Collar.metric f p (affine (z t)-p) (vel f (affine (z t)))) t := by
    simpa only [comp_apply,sub_zero] using
      (Collar.energy_rate (p:=p) (hz.affine_rate (hz.height_pos hw t).ne')).sub_const d
  refine ⟨d,lt_min (Collar.radius_pos hs.2.1 hs.2.2.ne') hpos,rfl,?_⟩
  intro t ht
  rcases ht.eq_or_lt with rfl|ht
  · exact min_le_right _ _
  apply le_of_lt
  apply sub_pos.mp
  apply FourCycles.Excursion.upcross (f:=v) ht (fun t _ => (hd t).differentiableAt) _
    (sub_nonneg.mpr (min_le_right _ _))
  intro u _ hu
  rw [(hd u).deriv]
  have he := (sub_eq_zero.mp hu).trans_le (min_le_left _ _)
  exact mul_pos (mul_pos two_pos (hz.height_pos hw _)) (by simpa using repels hs.2.1 hs.2.2 hs.1 (h₀ u) he)

theorem excludes (hs : vel f p=0 ∧ 0<det f p ∧ 0<tr f p)
    (hz : Trajectory f z) (hw : 0<(z 0).2) {v : Space} (hv : v∈Limit.omega z) (hb : 0<v.2) :
    affine v≠p := by
  obtain ⟨d,hd,_,he⟩ := energy_floor hs hz hw
  intro hh
  let E := fun x => Collar.energy f p (affine x-p)
  have hc : ContinuousAt E v := by
    have h := Wheel.chart_cont hb
    unfold E Collar.energy Collar.metric Collar.dot act
    fun_prop (disch:=positivity)
  have hl : E v<d := by simpa [E,hh,Collar.energy,Collar.metric,Collar.dot,act_zero] using hd
  obtain ⟨t,ht,hu⟩ := Limit.visit hv (hc.eventually_mem (Iio_mem_nhds hl)) 0
  exact hu.not_ge (he t ht.le)

end Chambers.Ascend.Spring