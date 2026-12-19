import SurgeSweep261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Surge
open FourCycles (DoubleParams)
variable {p:DoubleParams} {q C:ℝ} {m:Plane} {r:Slice}
namespace Sweep
open Chambers.Affine
variable {t:ℝ}
variable {u:Arc}
def lead (q C:ℝ) (p:Plane):Plane:=(q*p.1^2-p.1*p.2+C*p.2^2,p.1*p.2)
def tail (q C:ℝ) (r:Slice) (p:Plane):Plane:=((1+K r)*p.1+e q C r*p.2+j q C r,K r*clock q)
lemma full:vel (F q C r) m=lead q C m+tail q C r m:=by
  rw [law];ext <;> simp [lead,tail,P,Q];ring
theorem det_frame:Affine.determinant (turn q C t)=B q C t:=by
  unfold turn Affine.determinant Affine.wedge B;ring
theorem det_beam:Affine.determinant (beam q C t)=(B q C t)^2:=by
  unfold beam Affine.determinant Affine.wedge A B;ring
theorem same:Affine.act (beam q C t) (lead q C (Affine.act (turn q C t) m))= (B q C t)^2 • lead q C m:=by
  ext <;> simp [Affine.act,beam,lead,turn,A,B] <;> ring
def last (q C:ℝ) (u:Arc) (p:Plane):Plane:=
  (dx q C u*p.1+dy q C u*p.2+baseP q C u,wy q C u*p.1+wx q C u*p.2+baseQ q C u)
theorem part (h:Clear q C u):Affine.act (beam q C u.2) (tail q C u.1 (Affine.act (turn q C u.2) m))=
    (B q C u.2)^2 • last q C u m:=by
  have hb:=h.nz
  ext <;> simp [Affine.act,beam,turn,tail,last,dx,dy,baseP,baseQ,wx,wy,front,back,one,two] <;> field_simp <;> ring
theorem changing (h:Clear q C u):Affine.act (beam q C u.2) (vel (F q C u.1) (Affine.act (turn q C u.2) m))=
    (B q C u.2)^2 • (lead q C m+last q C u m):=by rw [full,act_add,same,part h,smul_add]
def pivot (q C:ℝ) (u:Arc):Plane:=(wx q C u,wy q C u)
def send (q C:ℝ) (u:Arc) (p:Plane):=size q C u • (Affine.act (inv (turn q C u.2)) p+pivot q C u)
theorem mark_init (h:Area q C r):send q C (r,0) m=m:=by
  simp [send,(start h.T h.zone).2.1,pivot,wx,wy,back,turn,inv,adj,Affine.act,Affine.wedge,Affine.determinant]
theorem put (hq: -(1/2)<q) (h:Clear q C u):
    vel (F q C (move q C u)) (size q C u • (m+pivot q C u))=size q C u^2 • (lead q C m+last q C u m):=by
  have he:chart q C (move q C u)=placed q C u:=decode (p:=placed q C u) hq h.long
  have hh:1+2*q≠0:=by linarith only [hq]
  have hv:J q C u/(1+2*q)=(baseQ q C u-wx q C u*wy q C u)*size q C u^2:=by
    rw [h.equal,H,mul_assoc,mul_div_cancel_left₀ _ hh]
  rw [F,he]
  change vel ![Z q C u*size q C u^2,1+J q C u,Y q C u*size q C u,q,-1,C,J q C u/(1+2*q),0,0,0,1,0] _=_
  rw [hv]
  ext <;> simp [vel,hom,J,X,Y,Z,pivot,lead,last] <;> ring
theorem equation (hq: -(1/2)<q) (h:Clear q C u):
    vel (F q C (move q C u)) (send q C u m)=
      (size q C u^2/B q C u.2^2) • Affine.act (beam q C u.2) (vel (F q C u.1) m):=by
  have he:=changing (m:=Affine.act (inv (turn q C u.2)) m) h
  rw [act_inv _ _ (det_frame.trans_ne h.nz.ne')] at he
  rw [he,send,put hq h,smul_smul,div_mul_cancel₀ _ (sq_pos_of_pos h.nz).ne']
end Sweep
end Chambers.Rock.Surge