import SkiesJetLift261
import SkiesMiddleJoined261
import HoldUniform261
import HoldDiffer261

/-! Direct secant coordinates for the finite-sector mechanical
comparison. The finite saddle is fixed at (1,0). -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Jet
open Chambers.Affine Sct
def pres (k z y d:ℝ):Base:=(((1-z+d*y+2*y^2,-k*z-d*y-y^2),
  (d+y*(-(k-1)*z-d*y-2*y^2),d)),-y)
def axis (b z y w:ℝ):Matrix2:=((-b,-z),(-b*y+z*w*(1+y^2),-z*y))
def raw (k L W S:ℝ) (x:Plane):Plane:=(x.1-(W+1)*x.2+k*x.1^2-L*x.1*x.2-S*x.2^2,
  x.1-x.2+x.1*x.2)
theorem turned (k b y d:ℝ) (hb:0<b) (hy:0<y) (x:Plane):
    let z:=b/(1+b)
    let w:=b/y
    let L:=(1+b)*(2*k+1+d/y)
    let S:=(-b+(w^2+1)*z+k*b^2-L*b*z)/z^2
    let M:=axis b z y w
    raw k L (w^2) S (act M x)=w • act M (vel (pres k (z*(1+y^2)) y d).W x):=by
  dsimp only
  ext <;> simp [raw,axis,act,vel,hom,Base.W,SecWeak.S,pres,Base.a,Base.b,Base.h,Base.d] <;>
    field_simp <;> ring

namespace Table
variable (P:Table)
def z:=P.b/P.B
def w:=Real.sqrt (P.k*P.V)
def y:=P.b/P.w
def d:=P.y*P.r*(P.h-P.B)/P.B
def Zeta:=P.z*(1+P.y^2)
def sec:=pres P.k P.Zeta P.y P.d
def map:=axis P.b P.z P.y P.w
def rawF:=raw P.k (P.r*P.h) (P.k*P.V) (P.k*P.A*P.B*P.v)
def Wobbles:=P.Aligned ∧ P.h<P.A
theorem plus:1+P.b=P.B:=by unfold b;ring
theorem big : 0<P.B:=zero_lt_one.trans P.gt
theorem zp : 0<P.z:=div_pos P.bpos P.big
theorem ze : P.z*P.B=P.b:=div_mul_cancel₀ _ P.big.ne'
theorem ze' : 1-P.z=1/P.B:=by unfold z b;field_simp [P.big.ne'];ring
theorem wp : 0<P.w:=Real.sqrt_pos.mpr (mul_pos P.kpos P.Vpos)
theorem we : P.w^2=P.k*P.V:=Real.sq_sqrt (mul_pos P.kpos P.Vpos).le
theorem yp : 0<P.y:=div_pos P.bpos P.wp
theorem ye : P.y*P.w=P.b:=div_mul_cancel₀ _ P.wp.ne'
theorem ye' : P.y^2*(P.k*P.a*P.c)=P.b:=by
  unfold y;rw [div_pow,P.we,V];field_simp [P.kpos.ne',P.apos.ne',P.bpos.ne',P.cpos.ne']
theorem dp : 0≤P.d:=div_nonneg (mul_nonneg (mul_nonneg P.yp.le P.rpos.le) (sub_nonneg.mpr P.time)) P.big.le
theorem de : P.d*P.B=P.y*P.r*(P.h-P.B):=div_mul_cancel₀ _ P.big.ne'
theorem me : determinant P.map=P.z^2*P.w*(1+P.y^2):=by unfold map axis determinant wedge;ring
theorem mp : 0<determinant P.map:=by rw [P.me];have:=P.zp;have:=P.wp;positivity
theorem re : P.r=2*P.k+1:=by unfold r k;ring
theorem he (h:P.Aligned) : P.r*P.h=P.k*(P.A+P.B-P.v-1)-1:=by
  unfold Aligned H T a b c k r at *;linarith only [h]
theorem eqn (h:P.Aligned) (x:Plane):P.rawF (act P.map x)=P.w • act P.map (vel P.sec.W x):=by
  have hj:=turned P.k P.b P.y P.d P.bpos P.yp x
  have hf:P.b/P.y=P.w:=(div_eq_iff P.yp.ne').mpr (by rw [mul_comm,P.ye])
  have ht:P.B*(2*P.k+1+P.d/P.y)=P.r*P.h:=by
    rw [←P.re];field_simp [P.yp.ne'];linear_combination P.de
  have hs:(-P.b+(P.k*P.V+1)*P.z+P.k*P.b^2-P.r*P.h*P.b*P.z)/P.z^2=P.k*P.A*P.B*P.v:=by
    rw [P.he h]
    apply (div_eq_iff (pow_ne_zero _ P.zp.ne')).mpr
    unfold z V a b c;field_simp [P.big.ne'];ring
  dsimp only at hj
  rw [P.plus,hf,ht,show P.b/P.B=P.z from rfl,P.we,hs] at hj
  exact hj
end Table
end Chambers.Skies.Median.Jet