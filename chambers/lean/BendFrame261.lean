import BendLight261
import SpokeTrap261

/-! Undo a change of transverse line and a positive change of
    speed. The second equation takes the form XY+g again. -/
open Set Filter
noncomputable section
namespace Chambers.Flank
open Chambers.Affine Wheel
open Offset (Raw)
structure Tuck where
  X : Raw
  r : ℝ
  η : ℝ
  n : ℝ
  m : ℝ
  D : ℝ
namespace Tuck
variable (u : Tuck)
def bend : Coeff := ![u.X.j,u.X.d,u.X.e,u.X.q,u.X.B,u.X.C,
  (-u.m*u.η+u.n*u.η^2+u.D*u.X.g)/u.r,-u.η,u.m-2*u.n*u.η,0,u.r,u.n*u.r]
def level : Raw where
  q := u.X.q/u.r
  B := (u.X.B+u.n*u.r-2*u.n*u.X.q)/(u.r*u.D)
  C := (u.X.C-u.X.B*u.n+u.X.q*u.n^2)/(u.r*u.D^2)
  d := (u.r*u.X.d+u.X.B*u.η-2*u.X.q*u.m)/(u.r*u.D)
  e := (u.r*(u.X.e-u.X.d*u.n)+2*u.X.q*u.n*u.m-u.X.B*(u.m+u.n*u.η)+2*u.X.C*u.η)/(u.r*u.D^2)
  j := (u.X.q*u.m^2-u.X.B*u.m*u.η+u.X.C*u.η^2+u.r*(-u.X.d*u.m+u.X.e*u.η+u.r*u.X.j)+
        u.n*u.r*u.D*u.X.g)/(u.r*u.D^2)
  g := u.X.g
def map : Matrix2 := ((u.D/u.r,0),(-u.n/u.r,1/u.r))
def offset : Plane := (-u.m/u.r,u.η/u.r)
def height (p : Plane) := u.r*p.2-u.η
def lift (p : Plane) : Plane := ((u.r*p.1+u.m+u.n*u.height p)/u.D,u.height p)
theorem down (hr : 0<u.r) (hd : 0<u.D) (p : Plane) : act u.map (u.lift p)+u.offset=p := by
  ext <;> simp [map,lift,offset,height,act] <;>field_simp <;>ring
theorem direct (hr : 0<u.r) (hd : 0<u.D) : 0<determinant u.map := by
  simp [map,determinant,wedge];positivity
theorem push (hr : 0<u.r) (hd : 0<u.D) :
    Pushes u.map u.offset (u.D • u.level.make) u.bend := by
  refine ⟨(u.direct hr hd).ne',fun z => ?_⟩
  ext <;>simp [ext_apply,pairH,act,hom,map,offset,level,Raw.make,bend] <;>field_simp <;>ring

theorem forward (hr : 0<u.r) (hd : 0<u.D) (p : Plane) :
    vel u.bend p=act u.map (u.D • vel u.level.make (u.lift p)) := by
  have he := (u.push hr hd).forward (u.lift p)
  rw [u.down hr hd] at he
  simpa only [vel,smul_hom] using he

theorem sign (hr : 0<u.r) (hd : 0<u.D) (p : Plane) (hv : (vel u.bend p).2=0) :
    (vel u.level.make (u.lift p)).2=0 ∧
      (vel u.bend p).1=u.D^2/u.r*(vel u.level.make (u.lift p)).1 := by
  have he := u.forward hr hd p
  let q := vel u.level.make (u.lift p)
  have hu : (vel u.bend p).2= (u.D/u.r)*q.2 := by rw [he]; simp [q,map,act];ring
  have hh : q.2=0 := (mul_eq_zero.mp (hu.symm.trans hv)).resolve_left (div_pos hd hr).ne'
  refine ⟨hh,?_⟩
  rw [he]
  change (act u.map (u.D • q)).1=u.D^2/u.r*q.1
  simp [act,map,hh];ring
end Tuck
end Chambers.Flank