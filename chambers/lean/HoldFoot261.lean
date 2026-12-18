import HoldLabel261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold.Wall.Params
variable (p:Params) (z:ℝ)
def foot:= -p.i*p.v/(p.k*p.j)
def heightY:=p.m*(p.foot*(p.foot-1)*p.j/n p.m)
def far:=unframe p.m p.foot p.heightY
structure Core (p:Params) : Prop extends Seed p where
  width:|p.v|<p.b
  other:0<p.j
namespace Core
variable {p} (h:Core p)
include h
theorem foot_neg:p.foot<0:=by
  have hv:0<p.v/p.k:=div_pos_iff.mpr (mul_pos_iff.mp (by rw [mul_comm];exact h.side))
  unfold foot;rw [show -p.i*p.v/(p.k*p.j)= -(p.i/p.j)*(p.v/p.k) by ring]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos h.center h.other)) hv
theorem foot_scale:n p.m+p.s*p.foot=n p.m/p.j:=by
  unfold s foot;field_simp [h.toSeed.kn,h.center.ne',h.other.ne'];unfold j;ring
theorem ht:p.heightY≠0:=mul_ne_zero h.toSeed.mn
  (div_ne_zero (mul_ne_zero (mul_ne_zero h.foot_neg.ne (sub_neg.mpr (h.foot_neg.trans zero_lt_one)).ne)
    h.other.ne') (npos _).ne')
theorem turn:left p.m p.s p.foot p.heightY=0:=by
  unfold left heightY;rw [h.foot_scale]
  field_simp [h.other.ne',(npos p.m).ne'];ring
theorem stopped:right p.m p.r p.s p.foot p.heightY=0:=by
  have hk:=h.toSeed.kn
  have hv:=h.toSeed.vn
  have ht:=h.center.ne'
  have hj:=h.other.ne'
  have hb:=h.pos.ne'
  have hn: n p.m ≠0:=(npos p.m).ne'
  have he: (1+p.Z*p.foot)*p.j-p.k/p.i*p.foot*(p.foot-1)*p.j^2=1+p.b*p.v/p.k:=by
    unfold foot Z;field_simp;unfold i j;ring
  have hh:p.m^2*(1+p.b*p.v/p.k)=n p.m:=by rw [n,h.toSeed.square];field_simp;ring
  have hm:p.m^2*((1+p.Z*p.foot)*p.j-p.k/p.i*p.foot*(p.foot-1)*p.j^2)=n p.m:=by rw [he,hh]
  unfold right r s heightY
  field_simp at hm ⊢
  linear_combination (p.foot*(p.foot-1))*hm
theorem equilib:vel (p.base z).W p.far=0:=by
  rw [base,speed,far,coord]
  change unframe _ (left _ _ _ p.heightY) (right _ _ _ _ p.heightY)=0
  rw [h.turn,h.stopped];simp [unframe]
theorem ratio:Rich.Z p.r p.far-1=(p.v^2-p.k^2)/(p.k*(p.b*p.v+p.k)):=by
  have he:p.b*p.v+p.k≠0:=right_ne_zero_of_mul h.toSeed.key.ne'
  have hk:=h.toSeed.kn
  have hv:=h.toSeed.vn
  have ht:=h.center.ne'
  have hj:=h.other.ne'
  have hb:=h.pos.ne'
  have hh:p.m^2/n p.m=p.k/(p.b*p.v+p.k):=by
    apply (div_eq_div_iff (npos _).ne' he).mpr
    rw [n,h.toSeed.square];field_simp
  have eqn:Rich.Z p.r p.far=p.foot+(1-p.Z)*(p.m^2/n p.m)*(p.foot*(p.foot-1)*p.j):=by
    unfold Rich.Z far heightY unframe r;dsimp only;ring
  rw [eqn,hh]
  have he' : p.v*p.b+p.k≠0:=by rwa [mul_comm p.v]
  unfold foot Z;field_simp;unfold i j;ring
theorem ahead {f:Coeff} {z:ℝ} (hr:Stop f (p.base z) p.r):1<Rich.Z p.r p.far:=by
  have he:=hr.other hr.gate _ (h.equilib z) h.ht
  have hv:=hr.gate
  unfold Rich.cap at hv
  exact lt_of_mul_lt_mul_left (by linarith only [he,hv]) hr.axis_pos.le
theorem ordered {f:Coeff} {z:ℝ} (hr:Stop f (p.base z) p.r):|p.k| < |p.v|:=by
  have hp:0<p.k*(p.b*p.v+p.k):=by nlinarith only [mul_pos h.pos h.side,sq_nonneg p.k]
  have ht:=sub_pos.mpr (h.ahead hr)
  rw [h.ratio,div_pos_iff_of_pos_right hp] at ht
  nlinarith only [ht,sq_abs p.k,sq_abs p.v,abs_nonneg p.k,abs_nonneg p.v]
end Core
end Chambers.Sct.Hold.Wall.Params