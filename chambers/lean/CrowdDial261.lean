import CrowdSqueeze261

/-! The last part of the lone-weak homotopy. Lower the
quadratic coefficient at fixed roots. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
variable {w : Binest.Data} {r q : ℝ}

def surplus (w : Binest.Data) := freq w-w.P*w.A
def weight (w : Binest.Data) := w.X-w.Y+w.B-w.A
theorem surplus_eq (w : Binest.Data) : surplus w=w.q*weight w+w.B-w.A := by
  unfold surplus freq Binest.Data.D Binest.Data.P weight;ring
theorem gap_eq (w : Binest.Data) : w.right-w.left=(w.A+w.B)*surplus w := by
  rw [surplus_eq];unfold weight;linear_combination -diff w
theorem flow (w : Binest.Data) : w.right=w.B*freq w := by rw [right_form,freq];ring

namespace Roots
variable (h : Roots w)
include h
theorem burden : 0<weight w := by unfold weight;linarith only [h.Y,h.B,h.ax]
theorem tr : Chambers.tr (C w) w.a=(w.A+w.B)*surplus w/w.A := by rw [C,w.rateL h.A.ne',gap_eq]
theorem active (hv : 0<surplus w) : 0<Chambers.tr (C w) w.a := by
  rw [h.tr];exact div_pos (mul_pos (add_pos h.A h.B) hv) h.A
theorem turned : Node.Focus (jac (C w) w.a) ↔
    (w.A+w.B)*(surplus w)^2 < 4*w.q*w.A*(w.X-w.A)*(-w.Y-w.A) := by
  rw [Node.Focus,trace_jac,determinant_jac,h.tr,C,w.detL h.A.ne']
  have he : ((w.A+w.B)*surplus w/w.A)^2-4*(w.q*(w.A-w.X)*(w.A+w.B)*(w.A+w.Y)/w.A)=
      ((w.A+w.B)/w.A^2)*((w.A+w.B)*(surplus w)^2-4*w.q*w.A*(w.X-w.A)*(-w.Y-w.A)) := by
    field_simp [h.A.ne'];ring
  have hp := div_pos (add_pos h.A h.B) (sq_pos_of_pos h.A)
  conv_lhs => rw [←sub_neg,he]
  exact ⟨fun hh => sub_neg.mp (neg_of_mul_neg_right hh hp.le),fun hh=>mul_neg_of_pos_of_neg hp (sub_neg.mpr hh)⟩
theorem fresh (hq : 0<q) (hk : q≤w.q) : Roots (Crowd.fresh w q) :=
  ⟨hq,hk.trans_lt h.hi,h.A,h.B,h.ax,h.xy⟩
theorem dial (hc : Both (w.chart w.right) w.a w.b) (ht : 0<surplus w)
    (hr : 0<r) (hk : r≤1) (hh : w.B≤w.q*r*w.A) (hv : 0≤surplus (Crowd.fresh w (w.q*r^2))) :
    Both ((Crowd.fresh w (w.q*r^2)).chart (Crowd.fresh w (w.q*r^2)).right) w.a w.b := by
  let u := Crowd.fresh w (w.q*r^2)
  have hqr : w.q*r≤w.q := mul_le_of_le_one_right h.lo.le hk
  have hq : w.q*r^2≤w.q := by nlinarith only [hqr,mul_le_mul_of_nonneg_right hqr hr.le]
  have hu : Roots u := h.fresh (mul_pos h.lo (sq_pos_of_pos hr)) hq
  have hB : w.B≤w.A := hh.trans ((mul_le_mul_of_nonneg_right (hqr.trans h.hi.le) h.A.le).trans_eq (one_mul _))
  have hF : u.right≤r*w.right := by
    have ha : 0≤w.q*r*(w.A+w.X+w.B-w.Y)-w.B := by
      linarith only [hh,mul_pos (mul_pos h.lo hr) (show 0<w.X+w.B-w.Y by linarith only [h.X,h.B,h.Y])]
    rw [flow,flow]
    unfold freq Binest.Data.P Binest.Data.D u Crowd.fresh;dsimp only
    linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hk) h.B.le) ha]
  have hC : u.C=r^2*w.C := by unfold Binest.Data.C u Crowd.fresh;ring
  have ho : Oval (u.chart u.right) := by
    refine ⟨hu.lo,hu.hi,?_,zero_lt_one⟩
    have hg : w.right^2+4*(1-w.q)*w.C<0 := hc.gap
    have hs : u.C≤0 := by rw [hC];exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hc.toOval.cp.le
    have hk' := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hq) hs
    change u.right^2+4*(1-w.q*r^2)*u.C<0
    rw [hC] at hk' ⊢
    linarith only [hk',mul_neg_of_pos_of_neg (sq_pos_of_pos hr) hg,pow_le_pow_left₀ hu.right.le hF 2]
  apply hu.both ho le_rfl
  rcases (show 0≤surplus u from hv).eq_or_lt with hz|hz
  · left;rw [field_trace,←C,hu.tr,←hz,mul_zero,zero_div]
  have hS : surplus u≤r*surplus w := by
    rw [surplus_eq,surplus_eq]
    change w.q*r^2*weight w+w.B-w.A≤_
    linarith only [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hB),
      mul_nonneg (mul_nonneg (mul_pos h.lo hr).le (sub_nonneg.mpr hk)) h.burden.le]
  obtain ⟨K,hK,hk'⟩ := hc.top.showUp.resolve_left (fun he=>(h.active ht).ne' ((field_trace _ _).symm.trans he))
  have hcircle : Binest.Circle (C w) w.a K := ⟨hK,hk',hc.top.zero⟩
  have hf : Node.Focus (jac (C u) u.a) := by
    apply hu.turned.mpr
    change (w.A+w.B)*surplus u^2<4*(w.q*r^2)*w.A*(w.X-w.A)*(-w.Y-w.A)
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.le hS 2) (add_pos h.A h.B).le,
      mul_lt_mul_of_pos_left (h.turned.mp hcircle.focus) (sq_pos_of_pos hr)]
  exact h.transfer hu ho rfl rfl (hu.active hz) hf hcircle _ (h.permit_q hcircle hr hk hh)

theorem coefficient (hc : Both (w.chart w.right) w.a w.b) (ht : 0<surplus w)
    (hq : 0<q) (hk : q≤w.q) (hh : w.B≤q*w.A) (hv : 0≤surplus (Crowd.fresh w q)) :
    Both ((Crowd.fresh w q).chart (Crowd.fresh w q).right) w.a w.b := by
  let r := Real.sqrt (q/w.q)
  have hr : 0<r := Real.sqrt_pos.mpr (div_pos hq h.lo)
  have he : w.q*r^2=q := by unfold r;rw [Real.sq_sqrt (div_pos hq h.lo).le,mul_div_cancel₀ _ h.lo.ne']
  have hle : r≤1 := by
    by_contra! hn
    have h₁ : 1<r^2 := by nlinarith only [hn]
    linarith only [he,mul_lt_mul_of_pos_left h₁ h.lo,hk]
  have h' : q≤w.q*r := by linarith only [he,mul_le_mul_of_nonneg_left hle (mul_pos h.lo hr).le]
  rw [←he] at hv ⊢
  exact h.dial hc ht hr hle (hh.trans (mul_le_mul_of_nonneg_right h' h.A.le)) hv
end Roots
end Chambers.Fence.Crowd
