import SkiesMiddleWeak261
import SkiesMiddleNetFrame261
import SkiesMiddleTerminal261

/-! Positive trace at the unique admissible finite saddle
prevents a nonexpanding periodic image from escaping into a
saddle network. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median
open Chambers.Affine Chart Trine Projective Wheel
variable {w : Data} {f g : Coeff} {p : Plane} {M : Matrix2} {u : Plane}

def Single (f : Coeff) (p : Plane) := ∀N:Network f,∀z∈N.knots,0<z.2 ∧ affine z=p

theorem Single.pull (hc : Single g (act M p+u)) (ha : Pushes M u f g) : Single f p := by
  intro N z hz
  obtain ⟨he,hh⟩ := hc (liftNet ha N) _ ⟨z,hz,rfl⟩
  change 0<(rate (extFrame M u) z)⁻¹*z.2 at he
  have hw : 0<z.2 := pos_of_mul_pos_right he (inv_nonneg.mpr (Real.sqrt_nonneg _))
  unfold liftMap at hh
  rw [project_affine ha.nonsingular _ hw.ne'] at hh
  have h := congrArg (act (inv M)) (add_right_cancel hh)
  simp only [inv_act _ _ ha.nonsingular] at h
  exact ⟨hw,h⟩
theorem Single.push (hc : Single f p) (ha : Pushes M u f g) : Single g (act M p+u) := by
  apply Single.pull _ ha.inverse
  simpa [act_add,inv_act _ _ ha.nonsingular,add_assoc] using hc
theorem Single.expands (h : Single f p) (ht : 0<tr f p) : Limit.SoleKnot.Expands f := by
  refine ⟨Lift.up p,fun N z hz=>?_⟩
  obtain ⟨hw,he⟩ := h _ _ hz
  have hs := N.isSaddle hz
  refine ⟨he ▸ (Lift.up_affine hs.1 hw).symm,?_⟩
  have hv : radial f z=0 := by
    have hx := congrArg Prod.snd hs.2.1
    exact neg_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hw.ne')
  rw [Return.divS_affine _ hw.ne',hv,mul_zero,sub_zero,he]
  exact mul_pos hw ht
theorem single (h : w.Roots) (hu : 0<test w) (ht : tr w.f w.q^2≤4*det w.f w.q) : Single w.f w.s := by
  have hp : w.phase<0 := lt_of_not_ge (fun hv=>ht.not_gt (h.inner (h.after_gate hv)).2)
  intro N z hz
  obtain ⟨u,hq⟩ := N.pivot_of_three h.chart.infty.1 h.regular_roots h.chart.infty.2
  have hs : Ribbon w.f u N.support := .inr ⟨_,hq,rfl⟩
  rcases h.marks hq.zero hq.pos.le with rfl|rfl|rfl
  · exact (hp.not_gt (h.upper_phase hs)).elim
  · have hw := (is_finite h hq hu).1 _ (N.knot_mem hz)
    exact ⟨hw,h.knot_id hz hw⟩
  exact (hp.not_gt (h.lower_phase hs)).elim
end Chambers.Skies.Median