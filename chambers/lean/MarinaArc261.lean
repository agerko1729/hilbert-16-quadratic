import CornersRows261
import WheelNoLoop261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Marina
open Chambers.Affine
variable {f g:Coeff} {m:Plane} {q B C s t x:ℝ} {L:Matrix2}
def frame (q C:ℝ) (u:Plane):Matrix2:= ((u.1,q*u.2),(C*u.2,u.1))
def beam (q B C:ℝ) (u:Plane):Matrix2:=
  let X:=u.1^2+q*C*u.2^2
  let Y:=u.1*u.2
  ((X+B*Y,Y),((4*q*C-B^2)*Y,X-B*Y))
def mix (q C:ℝ) (u v:Plane):Plane:=
  (u.1*v.1+q*C*u.2*v.2,u.1*v.2+u.2*v.1)
def lead (q B C:ℝ) (z:Plane):Plane:=
  (q*z.1^2+B*z.1*z.2+C*z.2^2,z.1*z.2)
def D (q C:ℝ) (u:Plane):=u.1^2-q*C*u.2^2

theorem same (u z:Plane):lead q B C (act (frame q C u) z)=act (beam q B C u) (lead q B C z):=by
  ext <;> simp [act,frame,beam,lead] <;> ring
theorem det_frame (u:Plane):determinant (frame q C u)=D q C u:=by
  simp [determinant,wedge,frame,D];ring
theorem det_beam (u:Plane):determinant (beam q B C u)=(D q C u)^2:=by
  simp [determinant,wedge,beam,D];ring
theorem frame_mix (u v:Plane):frame q C (mix q C u v)=compose (frame q C u) (frame q C v):=by
  ext <;> simp [compose,act,frame,mix] <;> ring
theorem beam_mix (u v:Plane):beam q B C (mix q C u v)=compose (beam q B C u) (beam q B C v):=by
  ext <;> simp [compose,act,beam,mix] <;> ring

def phase (q C t:ℝ):Plane:=(Real.cos t,Real.sin t / Real.sqrt (-(q*C)))
def M (q C t:ℝ):=frame q C (phase q C t)
def N (q B C t:ℝ):=beam q B C (phase q C t)
theorem unitD (h:q*C<0):D q C (phase q C t)=1:=by
  have he:=Real.sq_sqrt (neg_nonneg.mpr h.le)
  have hn:=Real.sqrt_pos.mpr (neg_pos.mpr h)
  unfold D phase
  dsimp
  field_simp
  linear_combination Real.sqrt (-(q*C))^2 * Real.sin_sq_add_cos_sq t - Real.sin t^2 * he
theorem plus (h:q*C<0):phase q C (s+t)=mix q C (phase q C s) (phase q C t):=by
  have he:=Real.sq_sqrt (neg_nonneg.mpr h.le)
  have hn:=Real.sqrt_pos.mpr (neg_pos.mpr h)
  apply Prod.ext <;> dsimp [phase,mix]
  · rw [Real.cos_add]
    field_simp
    linear_combination -Real.sin s * Real.sin t * he
  rw [Real.sin_add];ring
@[simp] theorem startM:M q C 0=Id2:=by simp [M,frame,phase,Id2]
@[simp] theorem startN:N q B C 0=Id2:=by simp [N,beam,phase,Id2]
theorem dM (h:q*C<0):determinant (M q C t)=1:=by rw [M,det_frame,unitD h]
theorem dN (h:q*C<0):determinant (N q B C t)=1:=by rw [N,det_beam,unitD h,one_pow]
theorem M_add (h:q*C<0):M q C (s+t)=compose (M q C s) (M q C t):=by
  rw [M,plus h,frame_mix];rfl
theorem N_add (h:q*C<0):N q B C (s+t)=compose (N q B C s) (N q B C t):=by
  rw [N,plus h,beam_mix];rfl
theorem undo (h:q*C<0):compose (M q C (-t)) (M q C t)=Id2:=by rw [←M_add h,neg_add_cancel,startM]
theorem redo (h:q*C<0):compose (M q C t) (M q C (-t))=Id2:=by rw [←M_add h,add_neg_cancel,startM]

end Chambers.Rock.Marina
