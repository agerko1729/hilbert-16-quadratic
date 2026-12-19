import PorticoCharge261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Sprig
variable {Z Y:Plane→ℝ} {X:ℝ→ℝ} {d:Coeff} {u z:Data}
def A (X:ℝ→ℝ):=(X 1-X (-1))/2
def B (X:ℝ→ℝ):=(X 1+X (-1)-2*X 0)/2
def cubic (X:ℝ→ℝ) (x:ℝ):=∀t,X t=X 0+t*x+t^2*B X+t^3*(A X-x)
def quadratic (X:ℝ→ℝ):=∀t,X t=X 0+t*A X+t^2*B X
structure Stem (Z:Plane→ℝ):Prop where
  smooth:ContDiff ℝ 1 Z
  poly:Factor Z
  value:∀p q,cubic (fun t=>Z (p+t • q)) (fderiv ℝ Z p q)
  slope:∀p q v,quadratic (fun t=>fderiv ℝ Z (p+t • q) v)
lemma Stem.diff (h:Stem Z) (p):DifferentiableAt ℝ Z p:=h.smooth.differentiable one_ne_zero p
lemma Stem.add (h:Stem Z) (k:Stem Y):Stem (Z+Y):=by
  refine ⟨h.smooth.add k.smooth,Hill.combine h.poly k.poly,?_,?_⟩
  · intro p q t
    simp only [A,B,Pi.add_apply,fderiv_add (h.diff _) (k.diff _),add_apply]
    have hv:=h.value p q t;have hy:=k.value p q t
    simp only [A,B] at hv hy
    linear_combination hv+hy
  intro p q v t
  simp only [A,B,fderiv_add (h.diff _) (k.diff _),add_apply]
  have hv:=h.slope p q v t;have hy:=k.slope p q v t
  simp only [A,B] at hv hy
  linear_combination hv+hy
lemma pose:Stem (Data.pose u x):=by
  refine ⟨Data.pose_D,Data.factor,?_,?_⟩
  · intro p q t
    rw [Data.derivative];simp [A,B,Data.pose,Data.px,Data.py];ring
  intro p q v t
  simp [Data.derivative,A,B,Data.px,Data.py];ring
lemma corner:Stem (Hill.corner x y):=by
  refine ⟨Hill.smooth_corner,Hill.poly_corner,?_,?_⟩
  · intro p q t
    rw [Hill.corner_D];simp [A,B,Hill.corner];ring
  intro p q v t
  simp [Hill.corner_D,A,B];ring
def axis (t:ℝ) (p:Plane):=p.1-t*p.2
def tilt (f:Coeff) (t y:ℝ) (p:Plane):=y*axis t p*axis t (vel f p)
lemma smooth:ContDiff ℝ 1 (tilt f t y):=by unfold tilt axis vel hom;fun_prop
lemma tilt_D:fderiv ℝ (tilt f t y) p q=y*(axis t q*axis t (vel f p)+axis t p*axis t (act (jac f p) q)):=by
  have h:=directional ((smooth (f:=f) (t:=t) (y:=y)).differentiable one_ne_zero p) q
  let E:=affine_start p q
  let F:=local_speed f p q
  have ex:HasDerivAt (fun x:ℝ=>(p+x • q).1) q.1 0:=E.fst
  have ey:HasDerivAt (fun x:ℝ=>(p+x • q).2) q.2 0:=E.snd
  have fx:HasDerivAt (fun x:ℝ=>(vel f (p+x • q)).1) (act (jac f p) q).1 0:=F.fst
  have fy:HasDerivAt (fun x:ℝ=>(vel f (p+x • q)).2) (act (jac f p) q).2 0:=F.snd
  apply h.unique
  apply (((ex.fun_sub (ey.const_mul t)).const_mul y).fun_mul
    (fx.fun_sub (fy.const_mul t))).congr_deriv
  simp [axis];ring
def row (f:Coeff) (t:ℝ) (p:Plane):= (axis t (jac f p).2,-axis t (jac f p).1)
lemma tilt_P:Factor (tilt f t y):=by
  intro p
  let Q:=fun q:Plane=>row f t ((2:ℝ)⁻¹ • (p+q))
  have he (q):axis t (vel f q)-axis t (vel f p)=wedge (Q q) (q-p):=by
    simp [axis,vel,hom,Q,row,jac,wedge];ring
  refine ⟨fun q=>(y*axis t p) • Q q+(y*axis t (vel f q)) • (-t,-1),by unfold Q row axis jac vel hom;fun_prop,fun q=>?_⟩
  have h:=he q;simp [tilt,axis,wedge] at h ⊢
  linear_combination -y*(p.1-t*p.2)*h
lemma skew:Stem (tilt f x y):=by
  refine ⟨smooth,tilt_P,?_,?_⟩
  · intro p q t
    rw [tilt_D];simp only [A,B,tilt,parameter];simp [axis];ring
  intro p q v t
  simp only [A,B,tilt_D,parameter];simp [act,jac,axis];ring
end Sprig
end Chambers.Portico
