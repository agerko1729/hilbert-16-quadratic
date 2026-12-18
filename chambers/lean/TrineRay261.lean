import Trine261
import RibbonCut261

/-! On the upper half-disk a ray through the saddle cannot
be crossed beyond the saddle. The sign of transverse motion
on nearby cuts distinguishes its two sides. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Trine.Data
open Chambers.Affine Chart Wheel
variable (w : Data)
def turn (Z U : ℝ) := (w.A-w.k*(w.A-Z))*U^2+(w.A-Z)*((w.A-Z)*Z-w.U₁ Z)*U-
  (w.A-Z)*(w.k*(Z-w.A)*(Z-w.B)*(Z-w.C)*(Z+w.v))
def line (Z : ℝ) := (w.A-Z)*(w.B-Z)
def L (q : Space) := Gain.X w.f q-w.line (Gain.Z q)

namespace Good
variable {w} (h : w.Good) {Z U : ℝ} {q : Space} {S : Set Space}
include h

theorem rot₁ (hS : Ribbon w.f w.p S) (hq : q ∈ S) : 0 < q.1.2 := by
  have hf : w.f 6 ≠ 0 := (w.param 1).trans_ne one_ne_zero
  have hp := hS.side h.chart.1 hf (h.k_id.symm ▸ h.k) hq
  rw [w.pole] at hp
  exact pos_of_mul_pos_right hp (one_div_pos.mpr h.posA).le

theorem rot₂ (hS : Ribbon w.f w.r S) (hq : q ∈ S) : q.1.2 < 0 := by
  have hf : w.f 6 ≠ 0 := (w.param 1).trans_ne one_ne_zero
  have hp := hS.side h.chart.1 hf (h.k_id.symm ▸ h.k) hq
  rw [w.mark] at hp
  exact neg_of_mul_pos_right hp (div_neg_of_neg_of_pos (by norm_num) h.v).le

theorem turn_ok (hS : Ribbon w.f w.p S) (hq : q ∈ S) :
    0 ≤ w.turn (Gain.Z q) (Gain.X w.f q) := by
  have ht := hS.weak hq
  rw [h.sense,←Sense.wedge_speed hS.zero,w.pole] at ht
  have hy := h.rot₁ hS hq
  have hp : 0 < (1:ℝ)/w.A := one_div_pos.mpr h.posA
  have hu := nonneg_of_mul_nonneg_right ht hp
  have he : q.1.2^3*w.turn (Gain.Z q) (Gain.X w.f q) =
      w.A*wedge (Sense.vector (-w.A,1/w.A) q) (hom w.f q.1 q.2) := by
    unfold turn
    rw [←h.R₁,←h.T₁,←h.k_id]
    have hv : w.f 6=1 := w.param 1
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h.chart.1
    simp [wedge,Sense.vector,hom,Gain.X,Gain.Z,Gain.T,Gain.R,hv,h₁,h₂,h₃,h₄,h₅]
    field_simp [hy.ne',h.posA.ne'];ring
  exact nonneg_of_mul_nonneg_right (he.symm ▸ mul_nonneg h.posA.le hu) (pow_pos hy 3)

theorem ray (hz : Z < w.B) : w.turn Z (w.line Z) < 0 := by
  have he : w.turn Z (w.line Z) = (w.A-Z)^2*(w.B-Z)*
      (w.A*(w.B-w.A)+w.k*(w.A+w.v)*(w.C-w.A)-w.d) := by unfold turn line U₁ N;ring
  rw [he]
  exact mul_neg_of_pos_of_neg (mul_pos (sq_pos_of_pos (sub_pos.mpr (hz.trans h.hA))) (sub_pos.mpr hz))
    (sub_neg.mpr ((add_neg (mul_neg_of_pos_of_neg h.posA (sub_neg.mpr h.hA))
      (mul_neg_of_pos_of_neg (mul_pos h.posK (add_pos h.posA h.v)) (sub_neg.mpr (h.hB.trans h.hA)))).trans h.d))

theorem strip (hc : w.C < Z) (hb : Z < w.B) (ht : 0 ≤ w.turn Z U) (hl : U ≤ w.line Z) : U < 0 := by
  by_contra! hu
  have ha := sub_pos.mpr (hb.trans h.hA)
  have hr : 0 < w.k*(Z-w.A)*(Z-w.B)*(Z-w.C)*(Z+w.v) :=
    mul_pos (mul_pos (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h.posK (sub_neg.mpr (hb.trans h.hA)))
      (sub_neg.mpr hb)) (sub_pos.mpr hc)) (add_pos (h.hC.trans hc) h.v)
  have hn : w.A < 2*w.k*Z+w.N := by
    unfold N
    have he : 0 < w.A+w.v-w.B-w.C+2*Z := by linarith only [h.hA,h.v,h.hC,hc]
    linarith only [mul_pos h.posK he]
  have he : w.A*(w.B-Z) < (w.A-Z)*(2*w.k*Z+w.N)+w.d := by
    linarith only [mul_pos h.posA (sub_pos.mpr h.hA),mul_lt_mul_of_pos_left hn ha,h.d]
  have hp : (w.A-w.k*(w.A-Z))*U+(w.A-Z)*((w.A-Z)*Z-w.U₁ Z)<0 := by
    unfold line at hl
    unfold U₁
    linarith only [mul_lt_mul_of_pos_left he ha,mul_le_mul_of_nonneg_left hl h.posA.le,
      mul_nonneg (mul_pos h.posK ha).le hu]
  unfold turn at ht
  linarith only [ht,mul_nonpos_of_nonpos_of_nonneg hp.le hu,mul_pos ha hr]

end Good
end Chambers.Trine.Data