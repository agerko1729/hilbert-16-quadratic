import SurgeCob261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Surge
open FourCycles (DoubleParams)
variable {p:DoubleParams} {q C:ℝ} {m:Plane} {r:Slice}
variable {N M:ℝ}
def yaw (q C:ℝ) (r:Slice) (N:ℝ) (m:Plane):=
    (-q*m.1-(1-2*q)*C*m.2)*Q q r m+(1+q)*clock q*N*P q C r m
def lam (q C:ℝ) (r:Slice) (N M:ℝ):=(j q C r-lift q*N^2)/M
def J (q C:ℝ) (r:Slice) (N M:ℝ):=2*q*lam q C r N M-(1+q)*clock q*N
def remn (q C:ℝ) (r:Slice) (N M:ℝ):=C*M+e q C r+lam q C r N M
def remY (q C:ℝ) (r:Slice) (N M:ℝ) (m:Plane):=
  yaw q C r N m-J q C r N M*Q q r m+remn q C r N M*m.2*(m.2-N)
def baseY (q C:ℝ) (r:Slice) (N M:ℝ) (m:Plane):=
  m.1*m.2-C*m.2^2-q*clock q*N*m.1+lam q C r N M*m.2-lift q*N^2
theorem identity (h:Area q C r) (hk:K r=M*N) (hd:1+K r=M+N):
    remY q C r N M m+divg q r m*baseY q C r N M m=
      (m.2-q*clock q*N)*P q C r m+(m.1-2*C*m.2+lam q C r N M)*Q q r m:=by
  have hm:M≠0:=left_ne_zero_of_mul (hk ▸ h.k.ne')
  have he:j q C r=lam q C r N M*M+lift q*N^2:=by rw [lam,div_mul_cancel₀ _ hm,sub_add_cancel]
  have ha:1+q*2≠0:=by linarith only [h.lo]
  have hd':divg q r m=(1+2*q)*m.1+(M+N)-m.2:=by unfold divg;rw [←hd];ring
  unfold remY yaw J remn baseY P Q
  rw [he,hd',hd,hk]
  have hb:1+2*q≠0:=by linarith only [h.lo]
  unfold lift clock
  field_simp;ring
theorem fullY (h:Area q C r) (hk:K r=M*N) (hd:1+K r=M+N):Eqv q C r (remY q C r N M):=by
  refine ⟨baseY q C r N M,by unfold baseY;fun_prop,?_⟩
  intro z t hz
  rw [trace,identity h hk hd]
  have x:=xrate hz
  have y:=yrate hz
  have hu:=((((x.mul y).sub ((y.pow 2).const_mul C)).sub (x.const_mul (q*clock q*N))).add
    (y.const_mul (lam q C r N M))).sub_const (lift q*N^2)
  convert hu using 1 <;> first | rfl | simp;ring
end Chambers.Rock.Surge