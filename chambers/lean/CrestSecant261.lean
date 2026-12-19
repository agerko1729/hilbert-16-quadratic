/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
/- Power secants from the manuscript's ChamberNegativeMass. -/
import CrestShade261
import StrandRefNegativeMass261
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Crest
open FourCycles (Params)
open FourCycles.Confinement (slope slope_deriv c₁ c₂ det_eq)
open Ascend.Basin (Area Patch code form)
variable {p:Params} {y u:ℝ}
namespace Below

variable {q a z:ℝ}
theorem power (a : ℝ) (hy : 0 < y) :
    HasDerivAt (fun y : ℝ => y^a) (a*y^a/y) y := by
  convert! Real.hasDerivAt_rpow_const (p:=a) (Or.inl hy.ne') using 1
  rw [Real.rpow_sub_one hy.ne']; ring

private def G (q a z : ℝ) := a*(z-1)-(1+q*(z-1))*(z^a-1)
private def H (q a z : ℝ) := a-q*(z^a-1)-(1+q*(z-1))*(a*z^a/z)

private theorem DG (hz : 0 < z) : HasDerivAt (G q a) (H q a z) z := by
  have h := (hasDerivAt_id' z).sub_const 1
  refine ((h.const_mul a).fun_sub (((h.const_mul q).const_add 1).fun_mul
    ((power a hz).sub_const 1))).congr_deriv ?_
  unfold H; ring

private theorem DH (hz : 0 < z) :
    HasDerivAt (H q a) (a*z^a/z^2*(1-2*q-a+(-q)*(a+1)*(z-1))) z := by
  have h := hasDerivAt_id' z
  have h₁ := power a hz
  have h₂ := (((h.sub_const 1).const_mul q).const_add 1).fun_mul ((h₁.const_mul a).fun_div h hz.ne')
  refine ((((h₁.sub_const 1).const_mul q).const_sub a).fun_sub h₂).congr_deriv ?_
  field_simp; ring

private theorem Gpos (hq : q < 0) (ha : 0 < a) (hb : a ≤ 1-2*q) (hz : 1 < z) :
    0 < G q a z := by
  have hl : StrictMonoOn (H q a) (Ici 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
      (fun x hx => (DH (zero_lt_one.trans_le hx)).continuousAt.continuousWithinAt)
    rw [interior_Ici]
    intro x hx
    change 1 < x at hx
    have h₀ := zero_lt_one.trans hx
    have h₁ := sub_pos.mpr hx
    have h₂ := sub_nonneg.mpr hb
    have h₃ := neg_pos.mpr hq
    rw [(DH h₀).deriv]
    positivity
  have hc : StrictMonoOn (G q a) (Ici 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
      (fun x hx => (DG (zero_lt_one.trans_le hx)).continuousAt.continuousWithinAt)
    rw [interior_Ici]
    intro x hx
    change 1 < x at hx
    rw [(DG (zero_lt_one.trans hx)).deriv,←show H q a 1=0 by simp [H]]
    exact hl (mem_Ici.mpr le_rfl) hx.le hx
  simpa only [show G q a 1=0 by simp [G]] using hc (mem_Ici.mpr le_rfl) hz.le hz

def chord (q a u y : ℝ) := y^q*(u^a-y^a)/(u-y)

/-- The two splitting tests correspond to a=−2q and a=1−2q. -/
theorem decreases (hq : q < 0) (ha : 0 < a) (hb : a ≤ 1-2*q) :
    StrictAntiOn (chord q a u) (Ioo 0 u) := by
  have hd (y : ℝ) (hy : y ∈ Ioo 0 u) :
      HasDerivAt (chord q a u) (-y^q*y^a/(u-y)^2*G q a (u/y)) y := by
    have hy' := hy.1
    have hpow := (Real.rpow_pos_of_pos hy.1 a).ne'
    refine (((power q hy.1).fun_mul ((power a hy.1).const_sub (u^a))).fun_div
      ((hasDerivAt_id' y).const_sub u) (sub_pos.mpr hy.2).ne').congr_deriv ?_
    unfold G
    rw [Real.div_rpow (hy.1.trans hy.2).le hy.1.le a]
    field_simp; ring
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _) (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
  rw [interior_Ioo]
  intro y hy
  have hy' := hy.1
  have hgap := sub_pos.mpr hy.2
  have hG := Gpos hq ha hb ((one_lt_div hy').mpr hy.2)
  rw [(hd y hy).deriv,neg_mul,neg_div,neg_mul,neg_neg_iff_pos]
  positivity



theorem power_reg (a:ℝ) (hy:0<y):ContDiffAt ℝ 2 (fun y:ℝ=>y^a) y:=by
  have hh:(fun y:ℝ=>y^a) =ᶠ[𝓝 y] fun z=>Real.exp (Real.log z*a):=by
    filter_upwards [Ioi_mem_nhds hy] with z hz
    exact Real.rpow_def_of_pos hz _
  refine ContDiffAt.congr_of_eventuallyEq ?_ hh
  fun_prop (disch:=positivity)
theorem chord_pos (ha:0<a) (hy:y∈Ioo 0 u):0<chord q a u y:=
  div_pos (mul_pos (Real.rpow_pos_of_pos hy.1 _) (sub_pos.mpr (Real.rpow_lt_rpow hy.1.le hy.2 ha))) (sub_pos.mpr hy.2)
end Below
end Chambers.Crest