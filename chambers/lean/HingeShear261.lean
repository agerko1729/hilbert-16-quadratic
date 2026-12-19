import HingeOpen261
import HingeRoute261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {p:Raw} {x y r:ℝ}
variable {d t s k l h:ℝ}
def shear (v:Plane) (d t:ℝ):Matrix2:=((1-t*v.1*v.2,-t*(v.2^2+d)),(t*(v.1^2+d),1+t*v.1*v.2))
def slide (f:Coeff) (v:Plane) (d t:ℝ):=leftPair f (shear v d t)
theorem base (f:Coeff) (v:Plane) (d:ℝ):slide f v d 0=f:=by
  have h:shear v d 0=Id2:=by simp [shear,Id2]
  rw [slide,h,Node.left_id]
theorem vol (v:Plane) (d t:ℝ):determinant (shear v d t)=1+t^2*d*(Affine.sq v+d):=by
  simp [shear,determinant,wedge,Affine.sq];ring
theorem regular (v:Plane) (hd:0≤d) (t:ℝ):0<determinant (shear v d t):=by
  rw [vol];unfold Affine.sq;positivity
theorem turning (f:Coeff) (v:Plane) (hd:0<d) (ht:s<t):Wheel.Turns (slide f v d t) (slide f v d s):=by
  intro z
  rw [slide,slide,SaddleForm.vel_left,SaddleForm.vel_left]
  by_cases he:vel f z=0
  · simp [he,act_zero]
  right
  have hh (w:Plane):wedge (act (shear v d t) w) (act (shear v d s) w)=(t-s)*((wedge v w)^2+d*Affine.sq w):=by
    simp [shear,act,wedge,Affine.sq];ring
  rw [hh]
  exact mul_pos (sub_pos.mpr ht) (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd (Affine.sq_pos he)))
theorem persists (he:vel f z=0) (v:Plane) (d t:ℝ):vel (slide f v d t) z=0:=by
  rw [slide,SaddleForm.vel_left,he,act_zero]
def rate (f:Coeff) (z v:Plane) (d:ℝ):=spin f z v+d*((jac f z).1.2-(jac f z).2.1)
theorem tr_eq (f:Coeff) (v:Plane) (d t:ℝ) (z:Plane):tr (slide f v d t) z=tr f z+t*rate f z v d:=by
  rw [←trace_jac,slide,Node.jac_left,←trace_jac]
  simp [rate,spin,shear,trace,compose,wedge,act];ring
theorem det_eq (f:Coeff) (v:Plane) (d t:ℝ) (z:Plane):Chambers.det (slide f v d t) z=determinant (shear v d t)*Chambers.det f z:=
  SaddleForm.det_left ..
theorem det_flat (f:Coeff) (v:Plane) (t:ℝ) (z:Plane):Chambers.det (slide f v 0 t) z=Chambers.det f z:=by simp [det_eq,vol]
theorem degree (f:Coeff) (v:Plane) (hd:0≤d) (t:ℝ):leadingTag (slide f v d t)=leadingTag f:=
  Node.left_tag (regular v hd t) f
theorem slide_cont {X:Type*} [TopologicalSpace X] {f:X→Coeff} {v:X→Plane} {d t:X→ℝ}
    (hf:Continuous f) (hv:Continuous v) (hd:Continuous d) (ht:Continuous t):
    Continuous (fun x=>slide (f x) (v x) (d x) (t x)):=by
  apply SaddleForm.left_cont hf
  unfold shear;fun_prop
theorem gain (h:Direct f m) (hd:0≤d) (hv:v≠0):0<rate f m v d:=by
  have ha:=h (1,0) (by simp)
  have hb:=h (0,1) (by simp)
  simp [spin,wedge,act] at ha hb
  exact add_pos_of_pos_of_nonneg (h _ hv) (mul_nonneg hd (by linarith only [ha,hb]))

end Chambers.Hinge
