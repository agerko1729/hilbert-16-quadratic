import SkiesOsc261
import SkiesFinite261

/-! Ordinary Hopf birth on both trace walls. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Trine.Data.Roots
open Chambers.Affine Wheel Skies Chart
variable {w : Data} (h : w.Roots)
include h

theorem end_id : w.f 5= -w.k*w.A*w.B*w.C*w.v := by
  have he := h.R₁ 0
  unfold Gain.R at he
  linarith only [he]

theorem first_west (ht : tr w.f w.p=0) : 0 < Hopf.first w.f w.p := by
  have hd := h.marked.1.2
  have hy : 0<w.p.2 := by rw [w.pole];exact one_div_pos.mpr h.posA
  have he := @osc_sign w.original w.p w.A w.v (-w.B) (-w.C)
  rw [h.orig_id,show w.original.q=w.k from h.k_id,show w.original.B=w.m from h.shear,
    show w.original.C= -w.k*w.A*w.B*w.C*w.v from h.end_id] at he
  apply pos_of_mul_pos_right _ (pow_pos (div_pos (Real.sqrt_pos.mpr hd) hy) 3).le
  refine he ht hd hy.ne' h.posA (add_pos h.posA h.v) (sub_pos.mpr h.hA)
    (sub_pos.mpr (h.hB.trans h.hA)) h.k ?_ ?_ ?_ (by ring)
  · rw [w.pole];simp [pow_two]
  · rw [show w.p.2=1/w.A from congrArg Prod.snd w.pole,one_div,inv_pow,div_inv_eq_mul]
    have hh := h.dp;unfold shapeP at hh;linarith only [hh]
  have hh := h.tp
  rw [ht,mul_zero] at hh
  unfold m N
  linarith only [hh]

theorem first_east (ht : tr w.f w.r=0) : Hopf.first w.f w.r < 0 := by
  have hd := h.marked.2.2.2
  have hy : w.r.2<0 := by rw [w.mark];exact div_neg_of_neg_of_pos (by norm_num) h.v
  have he := @osc_sign w.original w.r w.v w.A w.B w.C
  rw [h.orig_id,show w.original.q=w.k from h.k_id,show w.original.B=w.m from h.shear,
    show w.original.C= -w.k*w.A*w.B*w.C*w.v from h.end_id] at he
  have hv := div_neg_of_pos_of_neg (Real.sqrt_pos.mpr hd) hy
  apply neg_of_mul_pos_right _ ((show Odd 3 by decide).pow_neg hv).le
  refine he ht hd hy.ne h.v (add_pos h.v h.posA) (add_pos h.v h.posB) (add_pos h.v h.hC)
    h.k ?_ ?_ ?_ (by ring)
  · rw [w.mark];simp [neg_div,pow_two,div_neg]
  · rw [show w.r.2= -1/w.v from rfl,neg_div,neg_sq,one_div,inv_pow,div_inv_eq_mul]
    have hh := h.dr;unfold shapeR at hh;linarith only [hh]
  have hh := h.tv
  rw [ht,mul_zero] at hh
  unfold U₂ N at hh
  unfold m N
  linarith only [hh]

end Chambers.Trine.Data.Roots
