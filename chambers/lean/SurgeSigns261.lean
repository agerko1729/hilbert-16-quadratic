import SurgeFacts261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Surge
open FourCycles (DoubleParams)
variable {p:DoubleParams} {q C:ℝ} {m:Plane} {r:Slice}
namespace Area
variable (h:Area q C r) {N:ℝ}
include h
theorem tilt (hh:0<N):0<τ q r N:=by
  apply div_pos _ (sub_pos.mpr h.zone)
  linarith only [mul_pos (show 0<1+q by linarith only [h.lo]) hh,h.hi]
theorem jump (hh:0<N):N/2<Surge.k q r N:=by
  unfold Surge.k
  linarith only [mul_pos (show 0<1/2+q by linarith only [h.lo]) hh,h.hi,h.tilt hh,skip (N:=N) h]
theorem cpos (hh:0<N):0<H q C r N:=by
  have ht:=h.tilt hh
  have hv:0<Surge.k q r N:=by linarith only [h.jump hh,hh]
  have hs:=sub_pos.mpr h.zone
  have hz:=h.mode
  unfold H lean
  exact add_pos (add_pos h.left (mul_pos ht (sub_pos.mpr h.bottom))) (by positivity)
theorem down:D₁ q C r<0:=by
  have he:1-(K r-1)*(1-q)<0:=by
    nlinarith only [h.three,mul_neg_of_pos_of_neg (sub_pos.mpr h.zone) h.hi]
  have hg:1-2*q+2*q/K r<2:=by
    linarith only [h.lo,div_neg_of_neg_of_pos (show 2*q<0 by linarith only [h.hi]) h.k]
  have hk:2<4*Surge.k q r 1*(K r-1):=by
    nlinarith only [mul_lt_mul_of_pos_right (h.jump one_pos) (sub_pos.mpr h.zone),h.three]
  by_contra! hu
  nlinarith only [h.ful₁,mul_nonneg hu (sub_pos.mpr h.zone).le,mul_neg_of_neg_of_pos he h.mode,
    mul_le_mul_of_nonneg_right hg.le h.zero,h.bottom,mul_lt_mul_of_pos_right hk h.mode]
theorem steep:D₂ q C r< -2*K r*a r:=by
  have ha:2<(1-q)*(K r-1):=by nlinarith only [h.three,mul_neg_of_neg_of_pos h.hi (sub_pos.mpr h.zone)]
  have hb:0<(1-q)*K r+q:=by linarith only [ha]
  have hg:(D₂ q C r+4*Surge.k q r (K r)*a r)*(K r-1)<0:=by
    rw [h.ful₂]
    nlinarith only [mul_lt_mul_of_pos_left h.bottom hb,h.turn,mul_lt_mul_of_pos_right ha (mul_pos h.k h.mode)]
  have he:=neg_of_mul_neg_left hg (sub_pos.mpr h.zone).le
  linarith only [he,mul_lt_mul_of_pos_right (h.jump h.k) h.mode]
end Area
end Chambers.Rock.Surge