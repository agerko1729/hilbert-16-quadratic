import SurgeNegative261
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
variable (h:Clear q C u)
include h
theorem moving:ContinuousAt (move q C) u:=by
  have ha:=h.cJ.continuousAt
  have hb:=h.cY.continuousAt
  have hc:=h.cZ.continuousAt
  have hd:=h.csize.continuousAt
  have hk: J q C u-1≠0:=(sub_pos.mpr h.long).ne'
  have hr: J q C u≠0:=(zero_lt_one.trans h.long).ne'
  unfold move data DoubleParams.U DoubleParams.V
  simp_rw [R]
  simp only [placed]
  fun_prop (disch:=assumption)
theorem sendAt:ContinuousAt (fun a:Arc×Plane=>send q C a.1 a.2) (u,m):=by
  have ha:=h.csize.continuousAt
  have hb:=h.cwx.continuousAt
  have hc:=h.cwy.continuousAt
  have hd:=h.nz.ne'
  unfold send pivot inv
  simp_rw [det_frame]
  unfold B at hd ⊢
  unfold turn Affine.act adj
  fun_prop (disch:=assumption)
theorem sending:ContinuousAt (fun v:Arc=>send q C v m) u:=
  (sendAt (m:=m) h).comp_of_eq (f:=fun v:Arc=>(v,m)) (x:=u) (continuousAt_id.prodMk continuousAt_const) rfl
theorem pay:ContinuousAt (tax q C) u:=by
  have ha:=h.cJ.continuousAt
  have hb:=h.cY.continuousAt
  have hc:=h.cZ.continuousAt
  have hd:=h.csize.continuousAt
  unfold tax proj;fun_prop
end Sweep
end Chambers.Rock.Surge