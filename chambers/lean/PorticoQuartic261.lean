import PorticoStrength261
import PorticoSpark261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
abbrev Data:=Plane×Plane
namespace Data
variable {u z:Data} {r:ℝ}
abbrev a (u:Data):=u.1.1
abbrev b (u:Data):=u.1.2
abbrev c (u:Data):=u.2.1
abbrev d (u:Data):=u.2.2
def model (u:Data):Coeff:=![0,0,-1,a u,b u,c u,0,1,0,d u,-2*a u,(1-b u)/2]
def delta (u:Data):Coeff:=![0,0,0,a u,b u,c u,0,0,0,d u,-2*a u,-b u/2]
def score (u:Data):=a u+c u
def pose (u:Data) (r:ℝ) (p:Plane):=
  r*(p.1^2+p.2^2)+a u*p.1^2*p.2+b u*p.1*p.2^2+c u*p.2^3+d u*p.1^3
def torsion (u z:Data) (r:ℝ):Data:=
  ((a z-2*r*a u,b z/2-r*b u),((c z-2*r*c u)/3,(r*(2*d u-1)-d z)/3))
def cost (u z:Data) (r:ℝ) (p:Plane):=
  r*a u*p.1^4+(r*(3*b u+2*d u-1)-d z)/3*p.1^3*p.2+
    (r*(c u-a u)+a z)*p.1^2*p.2^2+b z/2*p.1*p.2^3+(r*c u+c z)/3*p.2^4
def px (u:Data) (r:ℝ) (p:Plane):=2*r*p.1+2*a u*p.1*p.2+b u*p.2^2+3*d u*p.1^2
def py (u:Data) (r:ℝ) (p:Plane):=2*r*p.2+a u*p.1^2+2*b u*p.1*p.2+3*c u*p.2^2
lemma pose_D:ContDiff ℝ 1 (pose u r):=by unfold pose;fun_prop
lemma factor:Factor (pose u r):=by
  intro p
  let X:=fun q:Plane=>(r+a u*q.2)*(p.1+q.1)+b u*q.2^2+d u*(p.1^2+p.1*q.1+q.1^2)
  let Y:=fun q:Plane=>(r+b u*p.1)*(p.2+q.2)+a u*p.1^2+c u*(p.2^2+p.2*q.2+q.2^2)
  refine ⟨fun q=>(Y q,-X q),by unfold X Y;fun_prop,fun q=>?_⟩
  simp [X,Y,wedge,pose];ring
lemma derivative:fderiv ℝ (pose u r) p q=px u r p*q.1+py u r p*q.2:=by
  have h:=directional ((pose_D (u:=u) (r:=r)).differentiable one_ne_zero p) q
  let A:=affine_start p q
  have X: HasDerivAt (fun t:ℝ=>(p+t • q).1) q.1 0:=A.fst
  have Y: HasDerivAt (fun t:ℝ=>(p+t • q).2) q.2 0:=A.snd
  have h₁:=((X.fun_pow 2).fun_add (Y.fun_pow 2)).const_mul r
  have h₂:=((X.fun_pow 2).const_mul (a u)).fun_mul Y
  have h₃:=(X.const_mul (b u)).fun_mul (Y.fun_pow 2)
  have h₄:=(Y.fun_pow 3).const_mul (c u)
  have h₅:=(X.fun_pow 3).const_mul (d u)
  apply h.unique
  apply ((((h₁.fun_add h₂).fun_add h₃).fun_add h₄).fun_add h₅).congr_deriv
  simp only [px,py,zero_smul,add_zero,Nat.cast_ofNat,Nat.reduceSub,pow_one];ring
set_option maxHeartbeats 500000 in
lemma formula:flux (model u) (delta z) (pose (torsion u z r) r) p=cost u z r p:=by
  rw [flux,derivative]
  simp [px,py,pose,torsion,cost,vel,wedge,tr,hom,model,delta,a,b,c,d];ring
@[simp] lemma zero:vel (model u) 0=0:=by simp [model,vel,hom]
@[simp] lemma trace:tr (model u) p=p.2:=by simp [model,tr];ring
@[simp] lemma det0:det (model u) 0=1:=by simp [model,det]
lemma good:(0:Plane)∈(field (model u)).good:=by
  refine ⟨(field_eval ..).trans zero,?_⟩;rw [field_det,field_trace];norm_num
lemma rot:Rotor (model u):=by
  refine ⟨zero,fun p hp=>?_⟩
  have hv:=sq_pos hp;simp [Wheel.initial,jac,model,wedge,act,Affine.sq] at *;nlinarith only [hv]
lemma travel:model (u-t • z)=path (model u) (t,delta z):=by
  funext i;fin_cases i <;> simp [model,delta,path,a,b,c,d] <;> ring
end Data
end Chambers.Portico
