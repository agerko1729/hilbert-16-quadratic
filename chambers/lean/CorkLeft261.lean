import CorkRope261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Basin.Load
open FourCycles FourCycles.Saddle
variable {v:Params} {n:ℝ}
theorem left (hK:Load v) (hy:0<y) (ht:y<v.A) (hn:v.A<n)
    (heq:Saddle.F v y=Saddle.F v n) (hw:W v n=W v y):limitSlope v<Saddle.slope v y:=by
  have hq:=hK.mode.1
  have hu:=sub_pos.mpr ht
  have hr:0<y^2/((v.A-y)*(1+y)):=by positivity
  have he:v.α/v.A≤v.α*v.A/(y-v.A)^2:=by
    apply (div_le_div_iff₀ hq (sq_pos_of_ne_zero (sub_ne_zero.mpr ht.ne))).mpr
    linarith only [mul_pos hK.alpha (mul_pos hy (show 0<2*v.A-y by linarith only [ht,hq]))]
  have hb:=hK.bound hy
  have ha:v.β/2≤v.α/v.A:=(le_div_iff₀ hq).mpr (by linarith only [hK.full])
  have h:normSlope v y*(y^2/((v.A-y)*(1+y)))<v.θ:=by
    rcases le_or_gt (normSlope v y) 0 with hh|hh
    · exact (mul_nonpos_of_nonpos_of_nonneg hh hr.le).trans_lt hK.theta
    have hlo:y≤1/2:=by
      by_contra! hh'
      have hd:=div_le_div_of_nonneg_left hK.beta.le two_pos (show 2≤(1+y)^2 by nlinarith only [hh'])
      linarith only [hb,he,ha,hd,hK.theta,hh]
    have hl:normSlope v y≤v.β*loss y:=by
      unfold loss
      simp only [div_eq_mul_inv] at hb ha he ⊢
      linarith only [hb,he,ha,hK.theta]
    have hc:0<cap y:=by unfold cap;positivity
    have hp:0<n:=hq.trans hn
    have hm:n*y^2≤v.A^2*cap y:=by
      linarith only [mul_le_mul_of_nonneg_left (hK.cap₀ hy hlo hn heq) hp.le,
        mul_le_mul_of_nonneg_right (hK.bridge hy hlo hn heq).1 (mul_pos hc hq).le]
    have hd:v.A≤(v.A-y)*(1+y):=by
      linarith only [mul_nonneg hy.le (show 0≤v.A-1-y by linarith only [hK.size,hlo])]
    rw [←mul_div_assoc,div_lt_iff₀ (by positivity)]
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [mul_le_mul_of_nonneg_right hm hh.le,
      mul_le_mul_of_nonneg_left hl (mul_nonneg (sq_nonneg v.A) hc.le),
      mul_lt_mul_of_pos_left (trade hy) (mul_pos (sq_pos_of_pos hq) hK.beta),
      mul_lt_mul_of_pos_left (hK.estimate hy hlo hn heq hw) hq,mul_le_mul_of_nonneg_left hd (mul_pos hp hK.theta).le]
  rw [hK.formula hy ht.ne,show (y-v.A)*(1+y)=-((v.A-y)*(1+y)) by ring,div_neg]
  unfold limitSlope
  linarith only [mul_lt_mul_of_pos_left h hK.hk]
end Basin.Load
end Chambers.Sct.Inlet
