import HoldTrack261
import HoldCube261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold.Wall.Params
open Chambers.Affine
variable (p:Params)
def g:=Real.sqrt p.det0
def u:=n p.m*p.g
def l:=p.k/p.i
def axis:Matrix2:=((p.l,-p.l*p.i),(-p.l*p.m,p.l*(p.u+p.i*p.m)))
def frame (x:Plane):=act p.axis x
def F (x:Plane):Plane:=(lead x.1 x.2,p.tail x.1 x.2)
def G (x:Plane):Plane:=(0,p.tang x.1 x.2)
def lin (x y:Plane):Plane:=(leadD x.1 x.2 y.1 y.2,
  (1+p.det0-2*p.M*x.1-p.N*x.2)*y.1+(1-p.N*x.1-2*x.2)*y.2)
theorem at_frame (x:Plane):p.frame x=(p.l*Rich.Z p.m x,p.l*(p.u*x.2-p.i*Rich.Z p.m x)):=by
  ext <;>simp [frame,axis,act,Rich.Z] <;>ring
theorem at_move (a b:ℝ):p.frame (unframe p.m a b)=(p.l*a,p.l*(p.u*b-p.i*a)):=by
  rw [at_frame,coord];rfl
theorem at_det:determinant p.axis=p.l^2*p.u:=by simp [axis,determinant,wedge];ring
theorem lin_trace (x a b:Plane):wedge (p.lin x a) b+wedge a (p.lin x b)=p.bell x.1 x.2*wedge a b:=by
  simp [wedge,lin,leadD,bell];ring
namespace Seed
variable {p} (h:Seed p)
include h
theorem gt:0<p.g:=h.length
theorem gp:p.g^2=p.det0:=Real.sq_sqrt (mul_pos h.side h.pos).le
theorem kg:p.g*p.m=p.k:=mul_div_cancel₀ _ h.gt.ne'
theorem il:p.i*p.l=p.k:=mul_div_cancel₀ _ h.center.ne'
theorem gs:p.g*p.s=p.l*p.u:=by unfold l u s;ring
theorem gr:p.g*p.r= -p.l*(p.v+p.b):=by
  rw [r,mul_left_comm,h.kg];unfold l Z;ring
theorem gu:p.g*p.u=p.det0+p.k^2:=by unfold u n;rw [←h.gp,←h.kg];ring
theorem direct:0<determinant p.axis:=by
  rw [at_det];exact mul_pos (sq_pos_of_ne_zero (div_ne_zero h.kn h.center.ne')) (mul_pos (npos _) h.gt)
theorem flow (x y:ℝ):
    p.g*left p.m p.s x y = p.k*(x^2-x)-p.u*y-p.l*p.u*x*y ∧
    (p.g*p.u)*right p.m p.r p.s x y = (p.det0+p.k^2)*(x-x^2)+
      p.u*(p.k-p.l*(p.v+p.b)*x)*y-p.l*p.u^2*y^2:=by
  have hh:p.g*n p.m=p.u:=by unfold u;ring
  constructor
  · unfold left
    linear_combination (x^2-x)*h.kg - y*hh-x*y*h.gs
  unfold right
  linear_combination (x-x^2)*h.gu+p.u*y*h.kg+p.u*x*y*h.gr-p.u*y^2*h.gs
theorem speed (x y:ℝ) : p.F (p.l*x,p.l*(p.u*y-p.i*x))=
    p.g • p.frame (unframe p.m (left p.m p.s x y) (right p.m p.r p.s x y)):=by
  obtain ⟨ha,hb⟩:=h.flow x y
  rw [at_move]
  have hd:=h.il
  have he:p.i=1-p.k:=rfl
  apply Prod.ext
  · change lead _ _ = p.g*(p.l*left _ _ _ _)
    unfold lead
    linear_combination -p.l*ha+p.l*x^2*hd+p.l*x*he
  change p.tail _ _=p.g*(p.l*(p.u*right _ _ _ _ _-p.i*left _ _ _ _))
  unfold tail M N B j det0 at *
  linear_combination -p.l*hb+p.l*p.i*ha-p.l*x^2*(1+p.v*p.b)*hd+
    p.l*(-x*(1+p.k)+p.k*x^2-p.u*y)*he
theorem canon (z:ℝ) (x:Plane):p.F (p.frame x)=p.g • p.frame (vel (p.base z).W x):=by
  rw [at_frame,base,Wall.speed];exact h.speed _ _
end Seed
end Chambers.Sct.Hold.Wall.Params