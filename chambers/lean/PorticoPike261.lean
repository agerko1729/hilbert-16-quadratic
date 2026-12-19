import PorticoVault261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Hill
open Data (heat score a b c d model pose Tower H P R)
variable {A B W s r l:ℝ} {u z:Data}
lemma bounds (h:Tower u):0<zone u ∧ 0<1+heat u ∧ 0≤5*zone u-3:=by
  obtain ⟨ha,hb⟩:=zone_bounds h;repeat' constructor
  all_goals linarith only [ha,h.low]
lemma shine (h:Tower u):0<1-(cosine u)^2:=by
  have hi:=sq_pos_of_pos (edge h)
  apply pos_of_mul_pos_left _ (sq_nonneg (radius u));rw [perp];positivity
lemma power (h:Tower u):0<run u:=by
  rw [vg h];have:=shine h;have:=total h;have:=gap_pos h;positivity
lemma weak_bound (h:Tower u): (heat u)^2≤run u:=by
  by_cases hr:right u≤1
  · have ha:radius u≤2:=by unfold radius;nlinarith only [hr,edge h]
    have he:=gap_pos h
    have ht: -heat u<gap u:=by linarith only [gp h,mul_le_mul_of_nonneg_left ha he.le]
    rw [vg h]
    nlinarith only [mul_nonneg (sq_nonneg (zone u)) (shine h).le,mul_pos he (total h),mul_self_lt_mul_self (neg_nonneg.mpr h.high.le) ht]
  have hi:cosine u<0:=div_neg_of_neg_of_pos (by nlinarith only [lt_of_not_ge hr]) rad
  rw [vs h];have hh:=zone_bounds h
  nlinarith only [mul_neg_of_pos_of_neg (mul_pos (bounds h).1 (total h)) hi,hh.1,h.low,h.high,sq_nonneg (size u)]
lemma square (h:Tower u): (size u)^2≤run u+2:=by
  have ha:=zone_bounds h
  have hi:run u=3*(size u)^2-4*zone u*b u+(zone u)^2:=by rw [vs h,(eqs h).2];ring
  nlinarith only [hi,area (u:=u),sq_nonneg (a u),sq_nonneg (b u-zone u),ha.1,ha.2]
lemma water (h:Tower u):zone u*size u*(1-cosine u)≤run u:=by
  have hi:=zone_bounds h
  have hp:=total h
  have hz:= (bounds h).1
  rcases le_total (size u) (zone u) with hh|hh
  · have ht:=mul_pos hp (gap_pos h);unfold gap at ht
    linarith only [vs h,ht,mul_nonneg hz.le (sub_nonneg.mpr hh)]
  have ht:0<1-cosine u:=by nlinarith only [shine h]
  linarith only [vs h,mul_nonneg (by linarith only [hh,hp]:0≤3*size u-zone u) (sub_nonneg.mpr hh),
    mul_pos (mul_pos hz hp) ht]
lemma margin (h:Tower u): (5*zone u-3)*(1+zone u)≤4*(1+heat u)*(zone u)^2 ∧
    5*zone u-3≤2*(1+heat u)*zone u:=by
  have hk:=zone_bounds h
  have ha:0≤(1-zone u)*(3-2*zone u):=mul_nonneg (by linarith only [hk.2]) (by linarith only [hk.2])
  have he:=mul_nonneg (show 0≤1+zone u by linarith only [hk.1]) ha
  unfold zone at *;constructor <;>nlinarith only [he,h.high,sq_nonneg (heat u)]
lemma splurge (h:Tower u): (5*zone u-3)*(1+zone u)*(right u)^2≤(1+heat u)*run u*(radius u)^2 ∧
    (5*zone u-3)*size u*(right u)^2≤(1+heat u)*run u*radius u:=by
  obtain ⟨ha,hb⟩:=margin h
  have hi: (zone u)^2*(1-(cosine u)^2)≤run u:=by
    rw [vg h];have:=gap_pos h;have:=total h;exact le_add_of_nonneg_left (by positivity)
  constructor
  · refine (mul_le_mul_of_nonneg_right ha (sq_nonneg _)).trans ?_
    have he:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hi (sq_nonneg (radius u))) (bounds h).2.1.le
    rw [mul_assoc,perp] at he;linarith only [he]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (total h).le) (sq_nonneg _)).trans ?_
  have he:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (water h) (rad (u:=u)).le) (bounds h).2.1.le
  rw [mul_assoc,sine] at he;linarith only [he]
lemma factor_high:(radius u)^2+2*offset u*radius u≤X u*(right u)^2:=by
  have hv:0≤(offset u)^2*(3*(right u)^2+1):=by positivity
  unfold X factor radius offset at *;linarith only [hv]
lemma ceiling (h:Tower u): (5*zone u-3)*(1+zone u+2*size u*offset u)≤(1+heat u)*run u*X u:=by
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (edge h))
  obtain ⟨ha,hb⟩:=splurge h
  have hd:=mul_le_mul_of_nonneg_left hb (off h).le
  have he:=mul_le_mul_of_nonneg_left (factor_high (u:=u)) (mul_pos (bounds h).2.1 (power h)).le
  linarith only [ha,hd,he]
end Hill
end Chambers.Portico
