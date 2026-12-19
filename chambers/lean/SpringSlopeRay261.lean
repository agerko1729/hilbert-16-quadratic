import SpringSlope261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Spring
open Offset (Raw)
open FourCycles Confinement One.Stable Ascend
open Ascend.Basin.Peak (tail tail_le)
open Ascend.Basin.Vale (passes passage pace)
open Surge.Fold (Book point)
open Surge.Fold.Book (W V)
open Ascend.Basin.Shove (Key)
variable {f:Coeff} {p:Raw} {m:Plane} {G:Set Plane} {x y s t M N:ℝ} {v:Key}
open Chambers.Affine
namespace Slope
variable {r:ℝ} {z:Plane}
def beta (p:Raw) (r:ℝ):=(1-2*p.q)*r-p.B
def Ray (p:Raw) (r:ℝ):=0<r ∧ (1-p.q)*r^2=p.B*r+p.C ∧ 0<beta p r
theorem ray (hq:p.q<0) (hc:0<p.C):∃r,Ray p r:=by
  let A:=1-p.q
  have ha:0<A:=by unfold A;linarith
  let Δ:=p.B^2+4*A*p.C
  have hd:0<Δ:=by unfold Δ;positivity
  let b:=Real.sqrt Δ
  have hh:b^2=p.B^2+4*A*p.C:=Real.sq_sqrt hd.le
  have hk:0<b:=Real.sqrt_pos.mpr hd
  have hb:0<p.B+b:=by nlinarith only [hk,hh,mul_pos ha hc]
  let r:=(p.B+b)/(2*A)
  have hp:0<r:=div_pos hb (by positivity)
  have hu:(1-p.q)*r^2=p.B*r+p.C:=by
    change A*((p.B+b)/(2*A))^2=p.B*((p.B+b)/(2*A))+p.C
    field_simp;nlinarith only [hh]
  refine ⟨r,hp,hu,?_⟩
  unfold beta
  apply pos_of_mul_pos_left _ hp.le
  nlinarith only [hu,hc,mul_nonpos_of_nonpos_of_nonneg hq.le (sq_nonneg r)]
def side (p:Raw) (r:ℝ) (z:Plane):=beta p r*(z.1-r*z.2)-(p.d*r+p.e)
def frame (r:ℝ):FourCycles.Frame:=⟨(r,1),(-1,0),by simp [FourCycles.wedge]⟩
variable (hr:Ray p r)
include hr
theorem Ray.slides (t:ℝ) (N:ℝ):Ray (slide p N t) r:=hr
theorem Ray.horizon: (field p.make).T (frame r).v=0:=by
  simp [frame,field,Raw.make,Field.T,Field.quad,Poly.quad,Poly.eval]
  nlinarith only [hr.2.1]
theorem jac_eq:Affine.wedge (r,1) (act (jac p.make z) (r,1))=side p r z:=by
  simp [Affine.wedge,act,jac,Raw.make,side,beta]
  linear_combination 2*z.2*hr.2.1
theorem first (hd:Double p m):0<side p r m:=by
  rw [←jac_eq hr]
  have h:=Wheel.Wash.focus hd.view.2.2
  have ht:0<(jac p.make m).1.2:=by simpa [jac,Raw.make] using hd.1.pos
  exact pos_of_mul_pos_right (h.sign (e:=(r,1)) (by simp)) ht.le
theorem flank (hd:Double p m) (hg:(field p.make).PeriodicOrbit G) (ha:Surrounds G m) (hz:z∈G):
    0<side p r z:=by
  have hh:=rotation_aligned hg ha hd.view.2.2.1 (frame r) hr.horizon hz
  have he (u:Plane): (field p.make).rotation u (frame r).v=side p r u:=by
    rw [←jac_eq hr]
    simp [FourCycles.Field.rotation,field,frame,Affine.wedge,Raw.make,act,jac,Poly.dx,Poly.dy,Poly.tangent];ring
  rw [he] at hh
  exact pos_of_mul_pos_right hh (by simpa [field,Raw.make,Poly.dx] using hd.1.pos.le)
end Slope
end Chambers.Rock.Spring