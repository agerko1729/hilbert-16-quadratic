import SurgeMirror261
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
def left (q C t:ℝ):=1-q*(A q C t-t)
def mid (q C t:ℝ):=1+t*((1-4*q*C)*q+C)/2
def right (q C t:ℝ):=1-4*q*C+C*(A q C t+t)
def bend (q C t:ℝ) (v:Plane):=(left q C t-mid q C t)*v.1^2+
  (right q C t-mid q C t)*v.2^2+mid q C t*(v.1+v.2)^2
def high (q C t:ℝ):Prop:=0<mid q C t ∧ mid q C t<left q C t ∧ mid q C t<right q C t
theorem strong (h:Area q C r):∀ᶠ t in 𝓝 (0:ℝ),high q C t:=by
  have ha:ContinuousAt (mid q C) 0:=by unfold mid;fun_prop
  have hb:ContinuousAt (left q C) 0:=by unfold left A;fun_prop
  have hc:ContinuousAt (right q C) 0:=by unfold right A;fun_prop
  have hd:0<C:=Rock.cpos h.small
  have he:high q C 0:=by
    simp [high,mid,left,right,A]
    constructor <;> linarith only [h.hi,hd,mul_neg_of_neg_of_pos h.hi hd]
  exact (ha.eventually_const_lt he.1).and ((ha.eventually_lt hb he.2.1).and (ha.eventually_lt hc he.2.2))
theorem strict (h:high q C t) (hm:m≠0):0<bend q C t m:=by
  have hl:=sub_pos.mpr h.2.1
  have hr:=sub_pos.mpr h.2.2
  have hd:=h.1
  unfold bend
  by_cases ha:m.1=0
  · have hb:m.2≠0:=fun hb=>hm (Prod.ext ha hb)
    positivity
  positivity
def mat (q C:ℝ) (u:Arc):Matrix2:=size q C u • inv (turn q C u.2)
theorem direct (h:Clear q C u):0<Affine.determinant (mat q C u):=by
  have he:Affine.determinant (mat q C u)=size q C u^2/B q C u.2:=by
    unfold mat inv
    rw [det_frame]
    simp [Affine.determinant,Affine.wedge,adj,turn]
    have hv:=h.nz
    field_simp
    unfold B;ring
  rw [he]
  exact div_pos (sq_pos_of_pos h.height) h.nz
theorem wide (h:Clear q C u) (ht:0<u.2) (hs:high q C u.2) (hm:m≠0):
    0<Affine.wedge (Affine.act (mat q C u) m) (Affine.act (beam q C u.2) m):=by
  have he:Affine.wedge (Affine.act (mat q C u) m) (Affine.act (beam q C u.2) m)=
    size q C u/B q C u.2*u.2*bend q C u.2 m:=by
    unfold mat inv
    rw [det_frame]
    simp [Affine.wedge,Affine.act,adj,turn,beam,bend,left,mid,right]
    ring
  rw [he];exact mul_pos (mul_pos (div_pos h.height h.nz) ht) (strict hs hm)
theorem pushes (z:Plane):send q C u (m+z)=send q C u m+Affine.act (mat q C u) z:=by
  unfold send mat
  rw [act_add]
  ext <;> simp [Affine.act] <;> ring
end Sweep
end Chambers.Rock.Surge