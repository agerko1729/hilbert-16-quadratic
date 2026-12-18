import CoveChart261

/-! Every point of the rotation chart gives an opposite
    double equilibrium on the order-two weak surface. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Cove
open FourCycles
variable {v:Site} {m:Plane} {p:Params} {z:ℝ}
variable {b:Plane}
open Confinement
namespace Chart
variable (h:Chart b)
include h
theorem ratio:rho (plan b)=b.1:=by
  have hp:=h.1.1.1
  have ht:=h.1.tp
  change T b/(1+(T b/b.1-1))=b.1
  rw [show 1+(T b/b.1-1)=T b/b.1 by ring]
  field_simp
theorem tracer:chi (plan b) (n b)=b.2:=by
  change (1-(1-b.2*T b))/T b=b.2
  rw [div_eq_iff h.1.tp.ne'];ring
theorem identity:(1-2*b.1)*((1-b.2)*X b+b.1*b.2)=3*b.1:=by
  rw [mul_comm (1-b.2),h.1.ring_eq,sub_add_cancel,D]
  exact mul_div_cancel₀ _ h.1.den.ne'
theorem length:A b*(1-b.2)*X b=n b*(1+X b):=by
  have hb:=h.1.balance
  unfold L at hb
  have ht:0<1+2*Q b:=by linarith only [h.1.qp]
  have hr:=h.1.1.1
  unfold A n T;field_simp
  linear_combination h.identity - 2*b.1*hb
theorem size_eq:gap (plan b) (n b)*X b=n b:=by
  have he:=gap_eq (p:=plan b) h.1.qp (n b)
  rw [h.tracer] at he
  change A b*(1-b.2)=_ at he
  linear_combination h.length-X b*he
theorem split:Split (plan b) (n b):=by
  have hn:=h.1.width
  have hx:=h.1.pos
  have he:=price_eq (p:=plan b) h.1.qp hn
  change price (plan b) (n b)*n b^3=(Q b*n b-gap (plan b) (n b))*T b^2 at he
  constructor
  · change C b=_
    apply mul_right_cancel₀ (pow_ne_zero 3 hn.ne')
    rw [he,C]
    field_simp
    linear_combination T b^2*h.size_eq
  change E b+A b*C b=2*C b*n b-Q b*A b*T b^2/n b^2
  unfold E;ring
theorem ring_eq:bell (plan b) (n b)=0:=by
  have hx:=h.1.pos
  have he:gap (plan b) (n b)=n b/X b:=(eq_div_iff hx.ne').mpr h.size_eq
  unfold bell;rw [h.ratio,h.tracer,he]
  change Q b*(n b/X b+(2-b.2)*n b)-(1+b.1*b.2)*(n b/X b)=0
  have hb:=h.1.balance
  unfold L at hb;field_simp
  linear_combination n b*hb
theorem weak:(plan b).α=0:=by
  have hq:0<(plan b).q:=h.1.qp
  rw [Params.α,Params.R_at_A _ h.pos.ne' (by positivity)]
  change -(C b*A b^2+E b*A b+J b-(1+Q b)*T b^2)/(1+A b)=0
  unfold J;ring
theorem beta:0<(plan b).β:=by
  rw [h.split.beta h.1.width h.1.qp h.pos h.weak]
  refine mul_pos (sq_pos_of_pos (sub_pos.mpr h.1.hi)) (add_pos h.cp ?_)
  exact div_pos (mul_pos (mul_pos h.1.qp h.pos) (sq_pos_of_pos h.1.tp)) (sq_pos_of_pos h.1.width)
theorem wall:WeakWall (plan b):=by
  have hi:(plan b).q<1/3:=h.narrow.trans (by norm_num)
  have hq:0<(plan b).q:=h.1.qp
  have ha:0<(plan b).A:=h.pos
  have hc:0<(plan b).C:=h.cp
  have hh:row (plan b)=0:=(h.split.criterion h.1.width hq ha h.weak).mpr h.ring_eq
  refine ⟨ha,hq.ne',by linarith only [hq],hi,h.cp,h.beta,h.weak,(row_eq hq hi ha).mp hh,
    (star_iff hq ha).mpr (h.ratio.trans_lt h.1.1.2),?_⟩
  have ht:0<1-(plan b).q:=by linarith only [hi]
  unfold row at hh
  have hs:0<1-(plan b).q-(plan b).q*(plan b).A:=pos_of_mul_pos_right (show 0<(plan b).β*_ by rw [sub_eq_zero.mp hh];positivity) h.beta.le
  unfold Params.p Params.k
  rw [div_lt_iff₀ (by positivity)]
  linarith only [hs]
theorem other {y:ℝ} (hy:y<0):0≤(plan b).R y:=by
  have he:=factor (p:=plan b) h.pos h.1.qp h.weak y
  rw [Rpoly_eq _ hy.ne,h.split.cubic h.1.width] at he
  have ht:0<tail (plan b) (n b):=div_pos (mul_pos (mul_pos h.1.qp h.pos) (sq_pos_of_pos h.1.tp)) (sq_pos_of_pos h.1.width)
  apply nonneg_of_mul_nonneg_left _ (sq_pos_of_neg hy)
  rw [he]
  exact mul_nonneg_of_nonpos_of_nonpos (sub_neg.mpr (hy.trans h.pos)).le
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_neg.mpr ((mul_neg_of_pos_of_neg h.cp hy).trans ht)).le)
theorem old:Well (plan b):=⟨Fade.ranges h.wall h.1.qp,Fade.bounds h.wall h.1.qp,fun _ hy=>h.other hy⟩
theorem seam:Seam (plan b) (n b):=by
  have he:=factor (p:=plan b) h.pos h.1.qp h.weak (-n b)
  have hz: -n b≠0:=neg_ne_zero.mpr h.1.width.ne'
  rw [Rpoly_eq _ hz,h.split.cubic h.1.width,neg_add_cancel,zero_pow (by norm_num),zero_mul,mul_zero] at he
  have hs:Wire.Wall (plan b) (n b):=⟨h.1.width,(mul_eq_zero.mp he).resolve_right (pow_ne_zero 2 hz)⟩
  exact ⟨h.wall,h.1.qp,hs,hs.at_min h.old⟩
end Chart
end Chambers.Sct.Jump.Shoal.Cove
