import SurgeDirect261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Surge
open FourCycles (DoubleParams)
variable {p:DoubleParams} {q C:ℝ} {m:Plane} {r:Slice}
variable {s:ℝ}
def wedge (q C:ℝ) (r:Slice):=2*q*K r-D₂ q C r/a r
def wall (q:ℝ) (r:Slice):=1+2*q*(K r-1)
theorem overline (h:Area q C r):1<wedge q C r:=by
  have he:= (div_lt_iff₀ h.mode).mpr h.steep
  unfold wedge
  nlinarith only [he,mul_pos (show 0<1+2*q by linarith only [h.lo]) h.k,h.zone]
theorem relation:gain q C r s=(1-s)*wedge q C r-wall q r:=by
  unfold gain wt wedge wall;ring
theorem far (h:Area q C r):wall q r<0:=by unfold wall;linarith only [h.large]
theorem below (h:Area q C r) (hs:s<1):0<gain q C r s ∧ supplement q C r s<0:=by
  have ht:=div_pos (sub_pos.mpr hs) h.mode
  constructor
  · rw [relation]
    linarith only [mul_pos (sub_pos.mpr hs) (zero_lt_one.trans (overline h)),far h]
  unfold supplement wt H₂
  linarith only [mul_pos ht (h.cpos h.k),h.hi]
theorem above (h:Area q C r) (hs:K r<s):gain q C r s<0 ∧ 0<supplement q C r s:=by
  have hk:=sub_pos.mpr h.zone
  have ht:=h.zone.trans hs
  constructor
  · rw [relation]
    unfold wall
    nlinarith only [mul_lt_mul_of_neg_left (overline h) (sub_neg.mpr ht),hs,
      mul_pos (show 0<1+2*q by linarith only [h.lo]) hk]
  have he:lean q r (K r)<H₂ q C r:=by
    unfold H₂ H
    linarith only [h.left,mul_pos (h.tilt h.k) (sub_pos.mpr h.bottom)]
  have ha:2*a r<(s-1)*H₂ q C r:=by
    have hy:1/2<k q r (K r):=by linarith only [h.jump h.k,h.three]
    have hp:0<H₂ q C r:=h.cpos h.k
    nlinarith only [mul_lt_mul_of_pos_right hy h.mode,mul_lt_mul_of_pos_left he hk,
      mul_lt_mul_of_pos_right hs hp,hold (N:=K r) h]
  have hd:2<(s-1)*H₂ q C r/a r:=(lt_div_iff₀ h.mode).mpr ha
  have hh:supplement q C r s=2*q-1+(s-1)*H₂ q C r/a r:=by unfold supplement wt;ring
  linarith only [hd,h.lo,hh]
theorem base (h:Area q C r) (hb:b r=0):gain q C r s+(K r-1)*supplement q C r s=K r*(s-K r)/(K r-1):=by
  have ha:=h.mode
  have hp:=sub_pos.mpr h.zone
  unfold gain supplement wt
  field_simp
  linear_combination (s-1)*h.bridge₂ hb
end Chambers.Rock.Surge