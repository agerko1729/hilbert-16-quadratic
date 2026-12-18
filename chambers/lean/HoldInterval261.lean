import HoldBound261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold.Wall.Params
open Cut
variable {p:Params} {f:Coeff} {z:ℝ}
def strength (p:Params):= -3*p.W*p.num*p.l^2*(p.k^2*p.j/p.i)
namespace Track
variable (h:Track p)
include h
theorem between:lo (p.base z)<p.m ∧ p.m<hi (p.base z):=by
  apply Hold.between h.height
  rw [show (p.base z).a+(p.base z).d*p.m-p.m^2=n p.m+p.s by unfold base form Base.a Base.d n;ring]
  exact h.toCore.toSeed.wall
theorem strength_pos (hs:p.num<0):0<p.strength:=by
  have hw:=h.wind
  have hk:=h.toCore.toSeed.kn
  have hl:p.l≠0:=div_ne_zero hk h.center.ne'
  have hi:=h.center
  have hj:=h.other
  unfold strength
  exact mul_pos (mul_pos (mul_pos_of_neg_of_neg (by linarith only [hw]) hs) (sq_pos_of_ne_zero hl))
    (div_pos (mul_pos (sq_pos_of_ne_zero hk) hj) hi)
theorem pay_frame (x:Plane):p.pay (p.frame x).1=p.strength*(Rich.Z p.m x)^2*(1-Rich.Z p.m x)*(Rich.Z p.m x-p.foot):=by
  rw [at_frame];dsimp only
  unfold pay strength foot l;field_simp [h.toCore.toSeed.kn,h.center.ne',h.other.ne'];ring
theorem clear (hr:Edge f (p.point z)) (hs:p.num<0) {x:Plane}
    (hx:x∈sky (p.base z)):p.foot<Rich.Z p.m x:=by
  have hw:=h.stop hr
  have ha:=hw.air (h.toCore.toSeed.signEq.mpr hs)
  have hu:p.r-p.m≠0:=by
    have hh:=hw.toShut.contrary h.height
    rw [base,Wall.axis] at hh
    intro he;rw [sub_eq_zero.mp he] at hh
    exact hh.not_ge (mul_self_nonneg _)
  apply ha.divided h.toCore.foot_neg hu _ hx
  intro y hy he
  have ht:Rich.Z p.r y≤1:=(sky_angle hy).weak hw.center.1 hw.center.2
  have hl:=h.toCore.ahead hw
  have hm:(p.r-p.m)*(p.heightY-y.2)<0:=by
    unfold far unframe Rich.Z at hl
    unfold Rich.Z at ht he
    dsimp only at hl;linarith only [hl,ht,he]
  rw [base,Wall.speed,coord,he]
  have hf:=h.toCore.turn
  have hb:left p.m p.s p.foot y.2=(n p.m+p.s*p.foot)*(p.heightY-y.2):=by
    unfold left at *;linear_combination hf
  rw [hb,h.toCore.foot_scale,mul_left_comm]
  exact mul_neg_of_pos_of_neg (div_pos (npos _) h.other) hm
end Track
end Chambers.Sct.Hold.Wall.Params