import RockRoof261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Rock
open FourCycles Confinement One.Stable Ascend
open Perturb (coefficients)
open Offset (Raw)
open Tests (Ceiling chart spec)
variable {p:Raw} {F:FourCycles.Field} {m:Plane} {x y:ℝ}
open Chambers.Affine (Pushes act Matrix2)
variable {s:ℝ}
def shift (p:Raw) (m:Plane) (a:ℝ):Raw:=⟨p.q,p.B,p.C,p.d+(1-2*p.q)*a,p.e-p.B*a,
  p.j+(p.q-1)*a^2-(p.d+m.1)*a,p.g-a*m.2⟩
def move (m:Plane) (a:ℝ):Plane:=(m.1+a,m.2)
def linear (s:ℝ):Matrix2:=((1,0),(0,s))
def source (p:Raw) (m:Plane) (s:ℝ):Coeff:=
  ![s*(vel p.make m).1,s*(p.d+2*p.q*m.1+p.B*m.2),p.e+p.B*m.1+2*p.C*m.2,s*p.q,p.B,s*p.C,
    (vel p.make m).2,m.2,s*m.1,0,s,0]
theorem apply_shift (hs:s^2=1) (a:ℝ):
    Pushes (linear s) (move m (s*a)) (s • Wheel.bias (source p m s) a) (shift p m (s*a)).make:=by
  have hz:s≠0:=by rintro rfl;norm_num at hs
  apply Binest.push_vel
  · simpa [linear,Affine.determinant,Affine.wedge] using hz
  intro z
  rcases sq_eq_one_iff.mp hs with rfl|rfl <;>
    ext <;> simp [vel,hom,linear,move,act,Wheel.bias,shift,Raw.make,source] <;> ring
@[simp] theorem move_zero (m:Plane):move m 0=m:=by simp [move]
@[simp] theorem shift_zero (p:Raw) (m:Plane):shift p m 0=p:=by simp [shift]
theorem centered (hs:s^2=1):Pushes (linear s) m (s • source p m s) p.make:=by
  simpa only [Wheel.bias_zero,mul_zero,shift_zero,move_zero] using apply_shift (p:=p) (m:=m) hs 0
end Chambers.Rock