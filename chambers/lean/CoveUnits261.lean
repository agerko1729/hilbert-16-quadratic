import CoveBack261
import CoveForward261

/-! Linear scales used to put the double zero at
    unit distance and make the weak linearization
    a rotation. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Cove
open FourCycles
variable {v:Site} {m:Plane} {p:Params} {z:ℝ}
variable {b:Plane}
def r (b:Plane):=Real.sqrt (X b)
def d (b:Plane):=r b*b.2
def a (b:Plane):=b.1*d b
def P (b:Plane):=A b+n b
def M (b:Plane):=1+(1-b.2)*X b
def W (b:Plane):=P b*T b/(n b*r b)
def N (b:Plane):=n b*r b/P b
def H (b:Plane):=A b/P b
def B (b:Plane):=(1+2*Q b-b.2)*r b
namespace Chart
variable (h:Chart b)
include h
theorem rp:0<r b:=Real.sqrt_pos.mpr h.1.pos
theorem dp:0<d b:=mul_pos h.rp h.1.2.1
theorem ap:0<a b:=mul_pos h.1.1.1 h.dp
theorem pp:0<P b:=add_pos h.pos h.1.width
theorem wp:0<W b:=div_pos (mul_pos h.pp h.1.tp) (mul_pos h.1.width h.rp)
theorem square:r b^2=X b:=Real.sq_sqrt h.1.pos.le
theorem inverse:(1+2*Q b)*T b=1:=mul_inv_cancel₀ (ne_of_gt (by linarith only [h.1.qp]))
theorem key:a b*d b=K b:=by unfold a d K;rw [←h.square];ring
theorem shift:M b=1+D b-b.1*b.2:=by unfold M;linarith only [h.1.ring_eq]
theorem determinant:r b^2+M b=L b:=by rw [h.square];unfold M L;ring
theorem amp:N b*W b=T b:=by
  unfold N W;field_simp [h.pp.ne',h.rp.ne',h.1.width.ne']
theorem amp₂:H b*P b=A b:=div_mul_cancel₀ _ h.pp.ne'
theorem horizontal:H b*r b+N b=r b:=by
  unfold H N;field_simp [h.pp.ne'];unfold P;ring
theorem vertical:H b*M b-N b*r b=1:=by
  unfold H N;field_simp [h.pp.ne']
  unfold P M;rw [←h.square] at *
  have ht:=h.length
  rw [←h.square] at ht
  linear_combination ht
theorem slope:B b*W b=P b:=by
  unfold W B
  field_simp [h.1.width.ne',h.rp.ne',h.pp.ne']
  unfold n;linarith only [h.inverse]
theorem side:C b*B b^2=Q b*X b-1:=by
  have hh:B b=n b*r b/T b:=by
    rw [eq_div_iff h.1.tp.ne'];unfold B n
    linear_combination r b*h.inverse
  rw [hh,C,←h.square]
  field_simp [h.1.tp.ne',h.rp.ne',h.1.width.ne']
theorem diag:(E b-T b+2*A b*C b)*A b= -W b^2-T b^2:=by
  have hh:=h.length
  unfold E W C P;rw [←h.square] at hh ⊢
  have hr:=h.rp
  have hn:=h.1.width
  field_simp
  have he:n b=1-b.2*T b:=rfl
  linear_combination -T b^2*n b*hh - A b*r b^2*T b*n b*he + A b*r b^2*T b*n b*h.inverse
theorem corner:(E b-T b+2*A b*C b)*P b=(N b*r b-M b)*W b^2:=by
  apply mul_right_cancel₀ (show H b≠0 from (div_pos h.pos h.pp).ne')
  rw [mul_assoc,mul_comm (P b),h.amp₂,h.diag,←h.amp]
  linear_combination W b^2*(h.vertical-N b*h.horizontal)
end Chart
end Chambers.Sct.Jump.Shoal.Cove
