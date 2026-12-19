import ReefDomain261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Reef
open Offset (Raw)
variable {q B C d τ:ℝ}
namespace Domain
theorem convex (i:Kind):Convex ℝ (Domain i):=by
  intro x hx y hy a b ha hb ht
  have mixed {X Y:ℝ} (h:0<X) (k:0<Y):0<a*X+b*Y:=by
    rcases ha.eq_or_lt with rfl|ha
    · simpa [show b=1 by simpa using ht] using k
    exact add_pos_of_pos_of_nonneg (mul_pos ha h) (mul_nonneg hb k.le)
  have common {X Y:ℝ} (h:0≤X) (k:0≤Y):0≤a*X+b*Y:=add_nonneg (mul_nonneg ha h) (mul_nonneg hb k)
  refine ⟨?_,?_,?_,?_⟩
  · change -(1/2)<a*Q x+b*Q y
    linarith only [ht,mixed (sub_pos.mpr hx.1) (sub_pos.mpr hy.1)]
  · change a*Q x+b*Q y<0
    linarith only [mixed (neg_pos.mpr hx.2.1) (neg_pos.mpr hy.2.1)]
  · change 0<a*W x+b*W y+1+(a*Q x+b*Q y)-2*(a*V x+b*V y)
    linarith only [ht,mixed hx.2.2.1 hy.2.2.1]
  have hl:=hx.2.2.2
  have hr:=hy.2.2.2
  cases i with
  | low =>
    refine ⟨?_,mixed hl.2 hr.2⟩
    change 1+2*(a*Q x+b*Q y)<5*(a*V x+b*V y)
    have hh:=mixed (sub_pos.mpr hl.1) (sub_pos.mpr hr.1)
    unfold T at hh
    linarith only [ht,hh]
  | left =>
    change a*V x+b*V y≤a*Q x+b*Q y ∧ a*W x+b*W y<0
    exact ⟨by linarith only [common (sub_nonneg.mpr hl.1) (sub_nonneg.mpr hr.1)],
      by linarith only [mixed (neg_pos.mpr hl.2) (neg_pos.mpr hr.2)]⟩
  | right =>
    change a*Q x+b*Q y≤a*V x+b*V y ∧ a*V x+b*V y<0 ∧ _
    exact ⟨by linarith only [common (sub_nonneg.mpr hl.1) (sub_nonneg.mpr hr.1)],
      by linarith only [mixed (neg_pos.mpr hl.2.1) (neg_pos.mpr hr.2.1)],mixed hl.2.2 hr.2.2⟩
end Domain
end Chambers.Rock.Reef