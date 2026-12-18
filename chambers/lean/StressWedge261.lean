import StressBox261
import StressTrap261
/-! Compare two secant fields with the same vertical
divergence coefficient. The square root in the coordinate
change cancels the terms of order one in height exactly. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd.Stress
open Chambers.Affine Wheel
abbrev Diff := ℝ×ℝ×ℝ
namespace Diff
def H (p : Diff) := p.1
def W (p : Diff) := p.2.1
def C (p : Diff) := p.2.2
def B (p : Diff) := 3*p.W-p.C
def m (p : Diff) (z : Plane) := p.H*z.1+p.W*z.2
end Diff
abbrev Step := (SecPair.Base×Diff)×ℝ
namespace Step
variable (s : Step)
def P : SecPair.Base := s.1.1
def v : Diff := s.1.2
def t := s.2
def A := 1-s.P.a
def b := -s.P.r*s.P.u
def a' := s.A+2*s.t*s.v.H
def b' := s.b+s.t*s.v.B
def d' := s.P.d+s.t*s.v.C
def u' := s.P.v+s.t*s.v.H
def l (z : Plane) := 1-s.A*z.1-s.b*z.2
def u (z : Plane) := 1-s.a'*z.1-s.b'*z.2
def q (z : Plane) := z.1*(1-z.1)+s.d'*z.1*z.2-s.u'*z.2^2
def w (z : Plane) : Plane := (-z.2*s.u z,s.q z)
def E (z : Plane) := s.v.m z/s.l z
def N (z : Plane) := Real.sqrt (1-2*s.t*s.E z)
def j (z : Plane) := 2/(1+s.N z)
def move (z : Plane) : Plane := (z.1,z.2*s.N z)
def X (z : Plane) := s.v.H+s.A*s.E z
def Y (z : Plane) := s.v.W+s.b*s.E z
def motion (z y : Plane) : Plane := (y.1,s.N z*y.2-s.t*z.2*(s.X z*y.1+s.Y z*y.2)/(s.l z*s.N z))
def matchAt (R : SecPair.Base) := 1-R.a=s.a' ∧ -R.r*R.u=s.b' ∧ R.d=s.d' ∧ R.v=s.u'
theorem vector {R : SecPair.Base} (h : s.matchAt R) (z : Plane) : vel R.W z=s.w z := by
  rw [Inject.bare]
  unfold w u q
  rw [←h.1,←h.2.1,←h.2.2.1,←h.2.2.2]
  ext <;> simp [Inject.boost,vel,hom] <;> ring

def core (z : Plane) := (s.a'-1)*z.1^2+(s.d'+s.b')*z.1*z.2-s.u'*z.2^2
def tail (z : Plane) (n : ℝ) := s.P.d*z.1-s.P.v*(1+n)*z.2
def stress (z : Plane) (n j e r u q : ℝ) :=
   s.v.C*s.core z+(1-n^2*j+s.t*j*r*(s.v.W+s.b*e))*s.b*s.v.m z*q-
   u*s.v.m z*(j*s.tail z n+z.2*(s.A+s.t*s.b*r*j*(s.v.H+s.A*e)))
def out (z : Plane) := s.stress z (s.N z) (s.j z) (s.E z) (z.2/s.l z) (s.u z/s.l z) (s.q z/s.l z)
theorem nn (z : Plane) (hn : 0<s.N z) : s.N z^2=1-2*s.t*s.E z :=
  Real.sq_sqrt (Real.sqrt_pos.mp hn).le
theorem drift (z : Plane) (hn : 0<s.N z) : 1-s.N z=s.t*s.j z*s.E z := by
  unfold j
  field_simp
  linarith only [s.nn z hn]

private theorem algebra (a b t n j e l u q h w c x y f : ℝ) (hl : l≠0) (hn : n≠0)
    (he : e*l=h*x+w*y) (hu : u=l-t*(2*h*x+(3*w-c)*y)) (hN : n^2=1-2*t*e) :
    (-y*n*(l+t*b*y*j*e))*
      (n*q-t*y*((h+a*e)*(-y*u)+(w+b*e)*q)/(l*n))-
    (q-t*y*(c*x-h*y+j*e*f))*(-y*u)=
    t*y^2*(c*(q-x*u)+(1-n^2*j+t*j*(y/l)*(w+b*e))*b*(e*l)*(q/l)-
      (u/l)*(e*l)*(j*f+y*(a+t*b*(y/l)*j*(h+a*e)))) := by
  field_simp
  linear_combination y*l*q*hu + 2*t*y*l*q*he - y*l^2*q*hN

theorem turn (z : Plane) (hl : s.l z≠0) (hn : 0<s.N z) :
    wedge (vel s.P.W (s.move z)) (s.motion z (s.w z))=s.t*z.2^2*s.out z := by
  have he : s.E z*s.l z=s.v.m z := div_mul_cancel₀ _ hl
  have hu : s.u z=s.l z-s.t*(2*s.v.H*z.1+(3*s.v.W-s.v.C)*z.2) := by
    unfold u l a' b' Diff.B;ring
  have hv : vel s.P.W (s.move z)=
      (-z.2*s.N z*(s.l z+s.t*s.b*z.2*s.j z*s.E z),
       s.q z-s.t*z.2*(s.v.C*z.1-s.v.H*z.2+s.j z*s.E z*s.tail z (s.N z))) := by
    have hh:=s.drift z hn
    rw [Inject.bare];ext
    · simp [Inject.boost,vel,hom,move,l,A,b]
      linear_combination s.P.r*s.P.u*z.2^2*s.N z*hh
    simp [Inject.boost,vel,hom,move,q,d',u',tail]
    linear_combination (-z.2)*(s.P.d*z.1-s.P.v*(1+s.N z)*z.2)*hh
  rw [hv]
  unfold out stress
  rw [←he,show s.core z=s.q z-z.1*s.u z by unfold core q u;ring]
  exact algebra s.A s.b s.t (s.N z) (s.j z) (s.E z) (s.l z) (s.u z) (s.q z)
    s.v.H s.v.W s.v.C z.1 z.2 (s.tail z (s.N z)) hl hn.ne' he hu (s.nn z hn)
end Step
end Chambers.Fence.Crowd.Stress
