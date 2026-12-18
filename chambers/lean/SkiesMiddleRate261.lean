import SkiesMiddleNegative261

/-! Pointwise comparison of the divergence and a
secant flux at nonpositive trace. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median
open Chambers.Affine Chart Wheel Trine
def rise (w : Data) := 2*w.k+1
def split (w : Data) := w.D/rise w-w.C
variable {w : Data}
theorem rise_pos (h : w.Roots) : 0<rise w := by unfold rise;linarith only [h.k]
theorem split_id (h : w.Roots) : (split w+w.C)*rise w=w.D := by
  unfold split;rw [sub_add_cancel,div_mul_cancel₀ _ (rise_pos h).ne']
theorem split_bound (h : w.Roots) : split w∈Ioo (-w.v) w.A := by
  have hp := split_id h
  have hr := rise_pos h
  unfold rise Data.D at *
  constructor <;> apply lt_of_mul_lt_mul_right _ hr.le
  · linarith only [hp,mul_pos h.posK (sub_pos.mpr (h.hB.trans h.hA)),
      mul_pos h.posK (sub_pos.mpr h.hB),mul_pos (sub_pos.mpr h.k) h.hC,
      mul_pos (add_pos h.posK zero_lt_one) h.v]
  linarith only [hp,mul_pos h.posK (sub_pos.mpr h.hA),mul_pos h.posK (add_pos h.hC h.v),h.posA,h.hC]

namespace Mast
variable (r : Mast w) (h : w.Roots) {x : Plane} {z : ℝ→Plane} {t : ℝ}
def factor := rise w*(split w-w.C)/(w.k*(r.b-w.C))
def remnant := rise w*(r.b-split w)/(r.b-w.C)
def path (x : Plane) := rise w*Real.log x.2+r.factor*r.weight x
def impulse (x : Plane) := rise w*Data.arcQ (x,1)/x.2+r.factor*r.flux x
include h
theorem rem_pos : 0<r.remnant ∧ 0<r.σ*(r.b-w.C) := by
  have ht := split_bound h
  unfold remnant
  rcases r.shape with ⟨_,hb,hs⟩|⟨_,hb,hs⟩
  · rw [hb,hs,one_mul]
    have hh := sub_pos.mpr (h.hB.trans h.hA)
    exact ⟨div_pos (mul_pos (rise_pos h) (sub_pos.mpr ht.2)) hh,hh⟩
  rw [hb,hs,neg_one_mul]
  have hh := sub_neg.mpr ((neg_neg_of_pos h.v).trans h.hC)
  exact ⟨div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (rise_pos h) (sub_neg.mpr ht.1)) hh,neg_pos.mpr hh⟩
theorem test_sign (hd : (split w-w.C)*(r.σ*r.δ)≤0) : r.factor*r.δ≤0 := by
  have hh := (r.rem_pos h).2
  have he : r.factor*r.δ*(w.k*(r.σ*(r.b-w.C)))=rise w*((split w-w.C)*(r.σ*r.δ)) := by
    unfold factor;field_simp [h.posK.ne',right_ne_zero_of_mul hh.ne']
  exact nonpos_of_mul_nonpos_left (he.trans_le (mul_nonpos_of_nonneg_of_nonpos (rise_pos h).le hd)) (mul_pos h.posK hh)
theorem exact_rate (hx : 0<x.2) : tr w.f x-r.impulse x=
    -(r.remnant/x.2)*(dev w x)^2+w.U₁ w.C*x.2+r.factor*r.δ*r.waste x := by
  have hm : w.U₁ w.C=w.m+w.D*w.C-rise w*w.C^2 := by unfold Data.U₁ Data.D Data.m Data.N rise;ring
  have hb := right_ne_zero_of_mul (r.rem_pos h).2.ne'
  rw [h.trace,hm,show 2*w.k+1=rise w from rfl,←split_id h]
  unfold impulse remnant flux factor grad dev Data.arcQ
  dsimp only
  field_simp [h.posK.ne'];ring
theorem effect (hx : r.Domain x) (ht : tr w.f w.q≤0) (hd : (split w-w.C)*(r.σ*r.δ)≤0) :
    Defect w x (tr w.f x-r.impulse x) := by
  obtain ⟨hy,_,_,he⟩ := r.terms h hx
  apply decay (div_pos (r.rem_pos h).1 hy)
  rw [r.exact_rate h hy,←h.tq]
  linarith only [mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h.hC.le ht) hy.le,
    mul_nonpos_of_nonpos_of_nonneg (r.test_sign h hd) he]
theorem cimp (hx : r.Domain x) : ContinuousAt r.impulse x := by
  have ht := (r.terms h hx).1.ne'
  apply ContinuousAt.add _ (continuousAt_const.mul (r.cflux h hx))
  unfold Data.arcQ;fun_prop (disch := assumption)
theorem progress (hz : HasDerivAt z (vel w.f (z t)) t) (hx : r.Domain (z t)) :
    HasDerivAt (r.path ∘ z) (r.impulse (z t)) t := by
  have he : HasDerivAt (fun s=>(z s).2) (vel w.f (z t)).2 t := hz.snd
  rw [vel,r.velo h (z t,1)] at he
  apply ((((he.log (r.terms h hx).1.ne').const_mul (rise w)).add ((r.dweight h hz hx).const_mul r.factor))).congr_deriv
  unfold impulse;rw [mul_div_assoc]
end Mast
end Chambers.Skies.Median