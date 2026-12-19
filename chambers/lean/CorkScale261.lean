import CorkShoe261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet.Bowing
structure Tool where
  z:ℝ
  B:ℝ
  C:ℝ
  E:ℝ
  J:ℝ
namespace Tool
variable (w:Tool)
def N (u:ℝ):=1+w.z*u
def speed:=w.J*w.B
def left (p:Plane):=p.2+w.z*p.1
def right (p:Plane):=p.1+w.E*w.left p
def mat:Matrix2:=((w.B,-w.z*w.B),(-w.E*w.C,w.C+w.z*w.E*w.C))
def shell (u:ℝ):=(w.E+u/w.N u)*w.C/w.B
def Q (a:Sheet) (r:ℝ):=a.q*w.N a.u*w.N (m a)/(w.J*w.N r)
def L (a:Sheet):=n a/(w.N (m a)*w.B)
def view (a:Sheet) (r:ℝ):=make (w.Q a r) (w.shell a.u) (w.shell (m a)) (w.L a)
structure Law (a:Sheet) (r d e:ℝ):Prop where
  valid:a.Side
  b:0<w.B
  c:0<w.C
  j:0<w.J
  u:0<w.N a.u
  v:0<w.N (m a)
  rad:0<w.N r
  q:w.Q a r<1
  i:w.shell a.u<0
  k:w.shell (m a)<0
  vel:∀p,w.left (Chambers.vel (seek a r d e) p)=w.J*w.right p*(w.C+w.left p)-w.speed*w.left p
theorem value (p:Plane):w.right (act w.mat p)=w.B*p.1 ∧ w.left (act w.mat p)=w.C*p.2:=by
  unfold right left act mat;constructor <;>ring
theorem line (p:Plane) (u:ℝ) (hb:w.B≠0) (hn:w.N u≠0):
    (act w.mat p).1-u*(act w.mat p).2=w.N u*w.B*(p.1-w.shell u*p.2):=by
  unfold mat shell act
  field_simp
  unfold N;ring
namespace Law
variable {w} {a:Sheet} {r d e:ℝ} (h:w.Law a r d e)
include h
theorem fast:0<w.speed:=mul_pos h.j h.b
theorem orient:0<determinant w.mat:=by
  unfold mat determinant wedge;linarith only [mul_pos h.b h.c]
theorem config:Frame (w.view a r) ∧ m (w.view a r)=w.shell (m a) ∧ n (w.view a r)=w.L a:=
  fit ⟨div_pos (mul_pos (mul_pos h.valid.good.1.1 h.u) h.v) (mul_pos h.j h.rad),h.q⟩ h.i h.k
    (div_pos (bound h.valid).2.2 (mul_pos h.v h.b))
theorem sec (p:Plane):sc a (act w.mat p)=w.N a.u*w.B*sc (w.view a r) p:=w.line p _ h.b.ne' h.u.ne'
theorem ledge (p:Plane):bar a (act w.mat p)-n a=w.N (m a)*w.B*(bar (w.view a r) p-n (w.view a r)):=by
  unfold bar
  rw [h.config.2.1,h.config.2.2,w.line p _ h.b.ne' h.v.ne']
  unfold L
  rw [mul_sub (w.N (m a)*w.B) (p.1-w.shell (m a)*p.2),mul_div_cancel₀ _ (mul_pos h.v h.b).ne']
theorem key:w.Q a r*(w.speed*w.N r*w.B)=a.q*(w.N a.u*w.B)*(w.N (m a)*w.B):=by
  unfold Q speed;field_simp [h.j.ne',h.rad.ne']
theorem sends:Pushes w.mat 0 (w.speed • seek (w.view a r) (w.shell r) 0 0) (seek a r d e):=by
  let b:=w.view a r
  apply Binest.push_vel h.orient.ne'
  intro p;rw [add_zero]
  let v:=Chambers.vel (seek a r d e) (act w.mat p)
  let u:=Chambers.vel (seek b (w.shell r) 0 0) p
  rw [show Chambers.vel (w.speed • _) p=w.speed • u from smul_hom ..]
  change v=act w.mat (w.speed • u)
  have he:u.2=p.1-p.2+p.1*p.2:=by unfold u;rw [terms];ring
  have hy:w.left v=w.left (act w.mat (w.speed • u)):=by
    unfold v
    rw [h.vel,(w.value p).1,(w.value p).2,(w.value _).2]
    simp [he,speed];ring
  have hx:v.1-r*v.2=(act w.mat (w.speed • u)).1-r*(act w.mat (w.speed • u)).2:=by
    unfold v
    rw [axes,h.sec,h.ledge,w.line _ _ h.b.ne' h.rad.ne']
    have hg:=axes b (w.shell r) 0 0 p
    change u.1-w.shell r*u.2=w.Q a r*sc b p*(bar b p-n b) at hg
    change _=w.N r*w.B*(w.speed*u.1-w.shell r*(w.speed*u.2))
    unfold b at hg
    linear_combination -w.N r*w.B*w.speed*hg - sc (w.view a r) p*(bar (w.view a r) p-n (w.view a r))*h.key
  unfold left at hy
  apply Prod.ext
  · apply mul_left_cancel₀ h.rad.ne';unfold N;linear_combination hx+r*hy
  apply mul_left_cancel₀ h.rad.ne';unfold N;linear_combination hy-w.z*hx
end Law
end Tool
end Sheet.Bowing
end Chambers.Sct.Inlet
