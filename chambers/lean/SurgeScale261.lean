import SurgeCob261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Surge
open FourCycles (DoubleParams)
variable {p:DoubleParams} {q C:ℝ} {m:Plane} {r:Slice}
def pivot (q C:ℝ) (r:Slice) (m:Plane):=Q q r m*m.1-P q C r m*m.2
def scale (q C:ℝ) (r:Slice) (m:Plane):=
    ((1+K r)*m.1+e q C r*m.2+2*j q C r)*Q q r m-2*K r*clock q*P q C r m
def dP (q C:ℝ) (r:Slice) (m:Plane):=(2*q*m.1+1+K r-m.2)*P q C r m+(2*C*m.2-m.1+e q C r)*Q q r m
def dQ (q C:ℝ) (r:Slice) (m:Plane):=m.2*P q C r m+m.1*Q q r m
theorem dilate:scale q C r m+divg q r m*pivot q C r m=dQ q C r m*m.1-dP q C r m*m.2:=by
  unfold scale divg pivot dP dQ P Q;ring
theorem basis:Eqv q C r (scale q C r):=by
  refine ⟨pivot q C r,by unfold pivot P Q;fun_prop,?_⟩
  intro z t hz
  rw [trace,dilate]
  have x:=xrate hz
  have y:=yrate hz
  have hq:HasDerivAt (Q q r ∘ z) (dQ q C r (z t)) t:=by
    convert (x.mul y).add_const (K r*clock q) using 1 <;> first | rfl | simp [dQ];ring
  have hp:HasDerivAt (P q C r ∘ z) (dP q C r (z t)) t:=by
    have ht:=(((x.pow 2).const_mul q).add ((y.const_sub (1+K r)).mul x)).add ((y.pow 2).const_mul C)
    convert (ht.add (y.const_mul (e q C r))).add_const (j q C r) using 1 <;> first | rfl | simp [dP];ring
  convert (hq.mul x).sub (hp.mul y) using 1 <;> first | rfl | simp;ring
end Chambers.Rock.Surge