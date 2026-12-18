import TrineEnergy261
import TrineRate261
import TraceSpin261

/-! Centered field and its half-disk coordinates.
The orientation makes the right-hand focus counterclockwise. -/
open Set Function
noncomputable section
namespace Chambers.Trine.Data
open Chambers.Affine Chart Wheel
variable (w : Data)

def M : Matrix2 := ((1,0),(0,-1))
def shift := (-w.v,-1/w.v)
def center := change M w.shift w.f
def Y (q : Plane) := q.2+1/w.v
def pz (q : Plane) := 1/w.Y q
def pu (q : Plane) := (q.1+w.v-w.pz q)*w.pz q/w.H (w.pz q)
def place (z u : ℝ) : Plane := (z-w.v+u*w.H z/z,1/z-1/w.v)
def U₃ (z u : ℝ) := w.k*(z-w.v)*(z+w.C)+w.J z u*u
def line₂ (q : Plane) := q.1+w.v+w.B+w.C+w.B*w.C*w.Y q
def highY (q : Space) := q.1.2+q.2/w.v
def highL (q : Space) := q.1.1+(w.v+w.B+w.C)*q.2+w.B*w.C*w.highY q
def highZ (q : Space) := q.2/w.highY q
def highU (q : Space) := (q.1.1/w.highY q+(w.v-w.highZ q)*w.highZ q)/w.H (w.highZ q)
def highX (z u : ℝ) := (z-w.v)*z+u*w.H z

theorem frame : Pushes M w.shift w.f w.center := change_spec _ _ _ (by simp [M,determinant,wedge])
theorem base : act M w.r + w.shift = 0 := by ext <;> simp [act,M,w.mark,shift]
theorem heY (q : Space) : w.highY (extFrame M w.shift q) = y q := by
  simp [highY,ext_apply,M,shift,act,y];ring

theorem heL (q : Space) (hy : y q ≠ 0) :
    w.highL (extFrame M w.shift q) = y q*(X q+w.S (Z q)) := by
  rw [highL,w.heY];simp [ext_apply,act,M,shift,y,X,Z,S,Gain.Z]
  field_simp [neg_ne_zero.mp hy];ring

theorem affineY {q : Space} (hw : q.2 ≠ 0) : w.highY q=q.2*w.Y (affine q) := by
  unfold highY Y affine;field_simp

theorem affineL {q : Space} (hw : q.2 ≠ 0) : w.highL q=q.2*w.line₂ (affine q) := by
  unfold highL line₂;rw [w.affineY hw];unfold affine;field_simp;ring

theorem affineZ {q : Space} (hw : q.2 ≠ 0) : w.highZ q=w.pz (affine q) := by
  unfold highZ pz;rw [w.affineY hw];field_simp

theorem affineU {q : Space} (hw : q.2 ≠ 0) : w.highU q=w.pu (affine q) := by
  unfold highU pu;rw [w.affineZ hw,w.affineY hw]
  unfold pz affine;ring

theorem y_at (z u : ℝ) : w.Y (w.place z u) = 1/z := by simp [Y,place]
theorem z_at (z u : ℝ) : w.pz (w.place z u) = z := by simp [pz,w.y_at]

namespace Good
variable {w} (h : w.Good) {q : Plane} {z u : ℝ}
include h

theorem hand : 0 < determinant M * Network.sense w.f w.r := by
  rw [h.sense,w.mark];simp [determinant,M,wedge,div_eq_mul_inv,h.v]

theorem index : 0 < det w.f w.r := by
  rw [f,F,FourRoots.Row.form,Tilt.index];exact h.one.marks.2.2.1.2

theorem rate_r : w.v*tr w.f w.r = w.U₂ w.v := by
  rw [h.trace,w.mark];unfold D U₂ m N;field_simp [h.v.ne'];ring

theorem index_r : w.v*det w.f w.r = w.k*(w.v+w.C)*w.H w.v^2 := by
  have he := h.one.dr
  change w.v^2*det (w.row 1).base w.r = _ at he
  rw [f,F,FourRoots.Row.form,Tilt.index,(h.bounds.scale h.v.le).2.2.2]
  apply mul_left_cancel₀ h.v.ne'
  simp only [FourRoots.Row.R,row,P,B₁] at he ⊢
  linarith only [he]

theorem focal : Node.Focus (jac w.f w.r) ↔ w.J w.v 0^2 < 4*w.k*(w.v+w.C)*w.v := by
  have hv := h.v
  have hh := h.bounds.positive hv.le
  rw [Node.Focus,trace_jac,determinant_jac,J,mul_zero,add_zero,div_pow,div_lt_iff₀ (sq_pos_of_pos hh),←h.rate_r]
  rw [show 4*w.k*(w.v+w.C)*w.v*w.H w.v^2=w.v^2*(4*det w.f w.r) by linear_combination -4*w.v*h.index_r,
    mul_pow,mul_lt_mul_iff_right₀ (sq_pos_of_pos hv)]

theorem motion (q : Plane) : vel w.center q = ((vel w.f (q.1+w.v,-w.Y q)).1,(q.1+w.v)*w.Y q-1) := by
  have he := w.frame.forward (q.1+w.v,-w.Y q)
  have hu : act M (q.1+w.v,-w.Y q)+w.shift=q := by ext <;> simp [act,M,shift,Y];ring
  rw [hu] at he
  rw [he];ext <;> simp [act,M,h.transverse]
  ring

theorem low : vel w.center 0 = 0 := by
  rw [←w.base,w.frame.forward,show vel w.f w.r=0 from (Tilt.fixed _ _).symm.subset h.one.roots.2.2.1,act_zero,w.base]

omit h in
theorem corner : w.place w.v 0 = 0 := by simp [place]

theorem u_at (hz : 0 < z) : w.pu (w.place z u) = u := by
  unfold pu;rw [w.z_at];unfold place;field_simp [hz.ne',(h.bounds.positive hz.le).ne'];ring

theorem recover (hy : 0 < w.Y q) : w.place (w.pz q) (w.pu q)=q := by
  have hz : 0 < w.pz q := one_div_pos.mpr hy
  ext
  · unfold place pu;field_simp [hz.ne',(h.bounds.positive hz.le).ne'];ring
  simp [place,pz,Y]

theorem field (hz : 0 < z) :
    vel w.center (w.place z u) =
      ((w.k*(u*w.H z)^2+(w.U₂ z-z^2)*(u*w.H z)+w.R z)/z^2,u*w.H z/z^2) := by
  rw [h.motion,w.y_at]
  simp only [place]
  ext
  · have hs : w.f 6=1 := w.param 1
    rw [show w.R z=Gain.R w.f (-z) from (h.R₂ _).symm,←h.k_id,
        show w.U₂ z = -Gain.T w.f (-z) by rw [h.T₂,neg_neg]]
    simp [vel,hom,Gain.R,Gain.T,hs]
    field_simp;ring
  field_simp;ring

end Good
end Chambers.Trine.Data