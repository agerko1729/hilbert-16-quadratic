import MarinaArc261
import CornersScope261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Marina
open Chambers.Affine
variable {f g:Coeff} {m:Plane} {q B C s t x:ℝ} {L:Matrix2}
def poly (q B C:ℝ) (L:Matrix2):Coeff:=
  ![0,L.1.1,L.2.1,q,B,C,0,L.1.2,L.2.2,0,1,0]
theorem full (p:Plane) (w:ℝ):hom (poly q B C L) p w =lead q B C p+w • act L p:=by
  ext <;> simp [hom,poly,act,lead] <;> ring
@[simp] theorem zero:vel (poly q B C L) 0=0:=by simp [vel,hom,poly]
@[simp] theorem trace_zero:tr (poly q B C L) 0=trace L:=by simp [tr,poly,trace]
@[simp] theorem det_zero:det (poly q B C L) 0=determinant L:=by simp [det,poly,determinant,wedge];ring
@[simp] theorem jac_zero:jac (poly q B C L) 0=L:=by simp [jac,poly]
theorem inside (hq:q<0) (hc:0<C) (hl:0<determinant L):Corners.Room (poly q B C L) 0:=by
  exact ⟨Corners.ChamberTag hq hc rfl rfl rfl,zero,det_zero.symm ▸ hl⟩
def drift (q B C:ℝ) (L:Matrix2) (t:ℝ):=
  compose (N q B C t) (compose L (M q C (-t)))
def spun (q B C:ℝ) (L:Matrix2) (t:ℝ):=poly q B C (drift q B C L t)
def R (q B C t:ℝ):=compose (M q C (-t)) (N q B C t)
def direct (q B C:ℝ) (L:Matrix2) (t:ℝ):=leftPair (poly q B C L) (R q B C t)
theorem velocity:vel (direct q B C L t) m=act (R q B C t) (vel (poly q B C L) m):=
  leftPair_spec _ _ (m,1)
theorem dR (h:q*C<0):determinant (R q B C t)=1:=by rw [R,det_comp,dM h,dN h,mul_one]
theorem d_drift (h:q*C<0):determinant (drift q B C L t)=determinant L:=by
  rw [drift,det_comp,det_comp,dM h,dN h,mul_one,one_mul]
theorem drift_add (h:q*C<0):drift q B C L (s+t)=drift q B C (drift q B C L s) t:=by
  unfold drift
  rw [neg_add,M_add h,add_comm s t,N_add h]
  simp only [associate]
theorem transform (h:q*C<0):Pushes (M q C t) 0 (direct q B C L t) (spun q B C L t):=by
  refine ⟨(dM h).trans_ne one_ne_zero,?_⟩
  intro z
  rw [direct,leftPair_spec,R,act_comp,←act_comp,redo h,act_id]
  simp only [pairH,ext_apply,smul_zero,add_zero,spun,full,act_add,act_scale,drift,act_comp]
  rw [←act_comp (M q C (-t)),undo h,act_id]
  exact congrArg (· + _) (same (phase q C t) z.1)
@[simp] theorem begin:drift q B C L 0=L:=by simp [drift,Affine.id_comp,Affine.comp_id]
theorem finish:drift q B C L Real.pi= -L:=by
  ext <;> simp [drift,M,N,phase,compose,act,frame,beam]
theorem cont_poly:Continuous (poly q B C):=by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [poly] <;> fun_prop
theorem moving:Continuous (drift q B C L):=by
  unfold drift M N phase frame beam compose act;fun_prop
theorem live:Continuous (spun q B C L):=cont_poly.comp moving

end Chambers.Rock.Marina
