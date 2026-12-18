import SkiesRoots261

/-! A narrow strip below the finite saddle in reciprocal coordinates
suffices to separate returns about the leftmost focus from the equator. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Trine.Data.Roots
open Chambers.Affine Chart Wheel
variable (w : Data)
variable {w} (h : w.Roots) {Z U : ℝ} {q : Space} {S : Set Space}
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

theorem ray (hS : Ribbon w.f w.p S) (hz : Z < w.B) : w.turn Z (w.line Z) < 0 := by
  have he : w.turn Z (w.line Z) = -((w.A-Z)^2*(w.B-Z)*w.gate) := by
    unfold turn line U₁ N gate;ring
  rw [he]
  exact neg_neg_of_pos (mul_pos (mul_pos (sq_pos_of_pos (sub_pos.mpr (hz.trans h.hA)))
    (sub_pos.mpr hz)) (h.open_gate hS.focus).2)

theorem strip (hc : w.C < Z) (hb : Z < w.B) (hn : w.k*w.A*(w.B-Z) < w.gate)
    (ht : 0 ≤ w.turn Z U) (hl : U ≤ w.line Z) : U < 0 := by
  by_contra! hu
  have ha := sub_pos.mpr (hb.trans h.hA)
  have hz := h.hC.trans hc
  have hh : 0 < w.line Z := mul_pos ha (sub_pos.mpr hb)
  let t := U/w.line Z
  have ht₀ : 0 ≤ t := div_nonneg hu hh.le
  have ht₁ : 0 ≤ 1-t := sub_nonneg.mpr ((div_le_one hh).mpr hl)
  have he : U=t*w.line Z := (div_mul_cancel₀ _ hh.ne').symm
  let a := w.k*(Z-w.C)*(Z+w.v)
  let b := w.gate+(w.A-w.k*(w.A-Z))*(1-t)*(w.B-Z)
  have hp : 0 < a := mul_pos (mul_pos h.posK (sub_pos.mpr hc)) (add_pos hz h.v)
  have hq : 0 < b := by
    unfold b
    linarith only [hn,mul_nonneg (mul_nonneg (add_pos h.posA (mul_pos h.posK hz)).le ht₁) (sub_pos.mpr hb).le,
      mul_nonneg (mul_nonneg (mul_pos h.posK h.posA).le ht₀) (sub_pos.mpr hb).le]
  have hf : 0 < (1-t)*a+t*b := by
    rcases ht₀.eq_or_lt with ht₀|ht₀
    · simpa [←ht₀] using hp
    exact add_pos_of_nonneg_of_pos (mul_nonneg ht₁ hp.le) (mul_pos ht₀ hq)
  have hv : w.turn Z (t*w.line Z) = -((w.A-Z)^2*(w.B-Z)*((1-t)*a+t*b)) := by
    unfold turn line U₁ N a b gate;ring
  rw [he,hv] at ht
  exact (neg_neg_of_pos (mul_pos (mul_pos (sq_pos_of_pos ha) (sub_pos.mpr hb)) hf)).not_ge ht

end Chambers.Trine.Data.Roots
