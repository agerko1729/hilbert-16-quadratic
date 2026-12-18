import HoldForm261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold.Wall
abbrev Params:=ℝ×ℝ×ℝ
namespace Params
def k (p:Params):=p.1
def v (p:Params):=p.2.1
def b (p:Params):=p.2.2
def i (p:Params):=1-p.k
def j (p:Params):=1+p.v
def B (p:Params):=1+p.b
def H (p:Params):=(p.i+p.v+p.b)/3
def num (p:Params):=(p.H-1)*(p.k*p.v+p.b*(p.k-p.v))-p.k*p.v*p.b
def m (p:Params):=p.k/Real.sqrt (p.k*p.v*p.b)
def Z (p:Params):= -(p.v+p.b)/p.i
def r (p:Params):=p.Z*p.m
def s (p:Params):=n p.m*p.k/p.i
def base (p:Params) (z:ℝ):=form p.m p.r p.s z
def point (p:Params) (z:ℝ):SetPoint:=(p.base z,p.r)
structure Seed (p:Params):Prop where
  side:0<p.k*p.v
  pos:0<p.b
  center:0<p.i
variable {p:Params} {z:ℝ}
namespace Seed
variable (h:Seed p)
include h
theorem kn:p.k≠0:=left_ne_zero_of_mul h.side.ne'
theorem vn:p.v≠0:=right_ne_zero_of_mul h.side.ne'
theorem length:0<Real.sqrt (p.k*p.v*p.b):=Real.sqrt_pos.mpr (mul_pos h.side h.pos)
theorem square:p.m^2=p.k/(p.v*p.b):=by
  unfold m;rw [div_pow,Real.sq_sqrt (mul_pos h.side h.pos).le]
  field_simp [h.kn,h.vn,h.pos.ne']
theorem mn:p.m≠0:=div_ne_zero h.kn h.length.ne'
theorem same:0<p.m*p.v:=by unfold m;rw [div_mul_eq_mul_div];exact div_pos h.side h.length
theorem wall:0<n p.m+p.s:=by
  have he:n p.m+p.s=n p.m/p.i:=by
    unfold s;field_simp [h.center.ne'];unfold i;ring
  rw [he];exact div_pos (npos _) h.center
theorem size:p.s=(1+p.k/(p.v*p.b))*p.k/p.i:=by rw [s,n,h.square]
theorem pair:p.r*p.m=p.Z*(p.k/(p.v*p.b)):=by rw [r,mul_assoc,←pow_two,h.square]
theorem height:(p.base z).a=(p.b+p.k)*(p.k+p.v)/(p.b*p.v*p.i):=by
  change 1+p.s-p.r*p.m=_
  rw [h.pair,h.size,Z]
  field_simp [h.pos.ne',h.vn,h.center.ne'];unfold i;ring
theorem active:Rich.cap (p.base z) p.r=(p.b-p.k)*(p.v-p.k)/(p.b*p.v*p.i):=by
  rw [base,Wall.active,h.pair,h.size,Z]
  field_simp [h.pos.ne',h.vn,h.center.ne'];unfold i;ring
theorem width:Rich.w (p.base z) p.r=p.m^2*p.B*p.j/p.i:=by
  rw [base,Wall.width,h.pair,h.size,Z,h.square]
  field_simp [h.pos.ne',h.vn,h.center.ne'];unfold i B j;ring
theorem disc:Rich.D (p.base z)=(n p.m*p.m*(p.b-p.v)/p.i)^2:=by
  rw [base,Wall.disc,r,s,mul_pow,div_pow,mul_pow,mul_pow,h.square,Z]
  field_simp [h.pos.ne',h.vn,h.center.ne'];unfold i;ring
theorem sign:(p.base z).first=3*p.m*(p.b*p.v+p.k)*p.num/(p.b^2*p.v^2*p.i^2):=by
  have he:(p.base z).first=p.m*((2+p.Z)*(1+p.s+p.Z*p.m^2+p.m^2)+
    ((2+p.Z)*p.m^2+3*p.s)*p.Z*p.m^2):=by
    unfold Base.first SecWeak.ell base form Base.a Base.b Base.d Base.h r;ring
  rw [he,h.square,h.size,Z]
  field_simp [h.pos.ne',h.vn,h.center.ne'];unfold num H i;ring
theorem key:0<p.m*(p.b*p.v+p.k):=by
  have h₁:0<p.m*p.k:=by unfold m;rw [div_mul_eq_mul_div,←pow_two];exact div_pos (sq_pos_of_ne_zero h.kn) h.length
  nlinarith only [h₁,mul_pos h.pos h.same]
theorem signEq: (p.base z).first<0 ↔ p.num<0:=by
  rw [h.sign,div_neg_iff, mul_assoc 3]
  have he:0<p.b^2*p.v^2*p.i^2:=mul_pos (mul_pos (sq_pos_of_pos h.pos) (sq_pos_of_ne_zero h.vn)) (sq_pos_of_pos h.center)
  simp only [he.not_gt,he,and_false,false_or,and_true]
  exact ⟨fun hh=>neg_of_mul_neg_right hh (mul_pos (by norm_num) h.key).le,
    mul_neg_of_pos_of_neg (mul_pos (by norm_num) h.key)⟩
end Seed
end Params
end Chambers.Sct.Hold.Wall