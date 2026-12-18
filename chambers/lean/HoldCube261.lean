import HoldMotion261
/-! A cubic polynomial correcting the derivative of the angular-wall family. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold.Wall.Params
variable (p:Params)
def lead (x y:ℝ):= -x-(1+x)*y
def tail (x y:ℝ):=(1+p.det0)*x+y-p.M*x^2-p.N*x*y-y^2
def bell (x y:ℝ):= -(p.N*x+3*y)
def tang (x y:ℝ):=(2*p.c*p.det0-2*p.e)*x-2*p.c*p.M*x^2-p.c*p.N*x*y
def const0:=p.k^2*p.v^2*p.W*p.b
def cube (x y:ℝ):=p.const0*(1+x)^3-p.c*p.N/3*x^3-p.e*(1+x)*x^2+
  p.f*(1+x)*lead x y-p.c/2*(x+y)*(x^2-2*lead x y)
def leadD (x y a b:ℝ):= -a-a*y-(1+x)*b
def cubeD (x y a b:ℝ):=
  3*p.const0*(1+x)^2*a-p.c*p.N*x^2*a-p.e*a*(2*x+3*x^2)+
  p.f*(a*lead x y+(1+x)*leadD x y a b)-p.c/2*((a+b)*(x^2-2*lead x y)+
    2*(x+y)*(x*a-leadD x y a b))
def pay (x:ℝ):= -3*p.W*p.num*x^2*(p.k-p.i*x)*(p.v+p.j*x)
set_option maxHeartbeats 4000000 in
theorem balance (x y:ℝ):
    p.cubeD x y (lead x y) (p.tail x y)-p.bell x y*p.cube x y-lead x y*p.tang x y=p.pay x:=by
  unfold cubeD cube pay tang bell leadD lead tail const0 det0 M e f N c W num H i j B
  ring
theorem cube_diff {x y:ℝ→ℝ} {a b t:ℝ} (hx:HasDerivAt x a t) (hy:HasDerivAt y b t):
    HasDerivAt (fun t=>p.cube (x t) (y t)) (p.cubeD (x t) (y t) a b) t:=by
  have hl:=hx.neg.sub ((hx.const_add 1).mul hy)
  have hc:=((hx.const_add 1).pow 3).const_mul p.const0
  have hd:=(hx.pow 3).const_mul (p.c*p.N/3)
  have he:=((hx.const_add 1).const_mul p.e).mul (hx.pow 2)
  have hf:=((hx.const_add 1).const_mul p.f).mul hl
  have hg:=((hx.add hy).const_mul (p.c/2)).mul ((hx.pow 2).sub (hl.const_mul 2))
  apply ((((hc.sub hd).sub he).add hf).sub hg).congr_deriv
  simp only [cubeD,leadD,lead,Pi.add_apply,Pi.neg_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply]
  norm_num;ring
end Chambers.Sct.Hold.Wall.Params