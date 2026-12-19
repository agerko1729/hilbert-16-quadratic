import SurgeForm261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Surge
open FourCycles (DoubleParams)
variable {p:DoubleParams} {q C:ℝ} {m:Plane} {r:Slice}
def P (q C:ℝ) (r:Slice) (m:Plane):=q*m.1^2+(1+K r-m.2)*m.1+C*m.2^2+e q C r*m.2+j q C r
def Q (q:ℝ) (r:Slice) (m:Plane):=m.1*m.2+K r*clock q
def divg (q:ℝ) (r:Slice) (m:Plane):=(1+2*q)*m.1+1+K r-m.2
theorem law:vel (F q C r) m=(P q C r m,Q q r m):=by
  rw [flow];ext <;> simp [vel,hom,P,Q] <;> ring
theorem trace:tr (F q C r) m=divg q r m:=by rw [flow];simp [tr,divg];ring
def dir (q C:ℝ) (r s:Slice):Coeff:=![K s*(C+a r+(1+2*K r)*lift q)+K r*a s-b s,K s,
   b s-a s-K s*(C+lift q),0,0,0,K s*clock q,0,0,0,0,0]
def action (q C:ℝ) (r s:Slice) (m:Plane):=Affine.wedge (vel (dir q C r s) m) (vel (F q C r) m)
def core (q C:ℝ) (r:Slice) (m:Plane):=
   (m.1-(C+lift q)*m.2+C+a r+(1+2*K r)*lift q)*Q q r m-P q C r m*clock q
theorem work (s:Slice):action q C r s m=K s*core q C r m+
    (a s*(K r-m.2)+b s*(m.2-1))*Q q r m:=by
  rw [action,law]
  simp [Affine.wedge,dir,vel,hom,core];ring
def road (r s:Slice) (x:ℝ):=r+x • s
@[simp] theorem from_zero (r s:Slice):road r s 0=r:=by simp [road]
theorem steps (r s:Slice):HasDerivAt (road r s) s 0:=by
  unfold road;simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const s).const_add r
theorem curve (s:Slice):HasDerivAt (F q C ∘ road r s) (dir q C r s) 0:=by
  let l:Coeff:=![K s*a s+K s^2*lift q,0,0,0,0,0,0,0,0,0,0,0]
  have he:F q C ∘ road r s=(fun x=>F q C r+x • dir q C r s + x^2 • l):=by
    ext t i
    simp only [comp_apply,flow,Pi.add_apply,Pi.smul_apply,smul_eq_mul,l,dir]
    fin_cases i <;> simp [road,j,e,K,a,b] <;> ring
  rw [he]
  have hh:=hasDerivAt_id' (0:ℝ)
  convert (((hh.smul_const (dir q C r s)).const_add (F q C r)).add ((hh.pow 2).smul_const l)) using 1 <;> first | rfl | simp
def changeCost (r s:Slice):=4*K s*a r+(K r-1)*a s
theorem charge (r s:Slice):HasDerivAt (cost ∘ road r s) ((K r-1)^3*changeCost r s) 0:=by
  have ha:= (hasDerivAt_id' (0:ℝ)).mul_const (a s) |>.const_add (a r)
  have hb:= (hasDerivAt_id' (0:ℝ)).mul_const (K s) |>.const_add (K r)
  convert ha.mul ((hb.sub_const 1).pow 4) using 1 <;> first | rfl | simp [changeCost];ring
end Chambers.Rock.Surge