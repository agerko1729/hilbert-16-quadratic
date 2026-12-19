import CrestDrive261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Crest
open FourCycles (Params Loop)
open Ascend.Basin (Area Patch code form)
open Chambers.Affine
variable {p:Params} {s z:Plane} {L:Loop p.field} {M:ℝ}
open Wheel Strand.March
variable {f:Coeff} {x:Plane} {G:Set Plane} {r:ℝ}
open Ascend.Basin.Turn
open FourCycles (Surrounds launch)
open FourCycles.One.Stable (Cross)
open ChamberFlightRadius (euclid diameterPair)
variable {m:Plane} {J:ℝ}
open scoped ContDiff
variable {k:Coeff}
namespace Transfer
variable {U:Plane→ℝ} {α:ℝ}
variable {W:Plane→ℝ}
variable {b:ℝ→ℝ}
open Bautin (model)
variable {A B:ℝ→ℝ} {u y t:ℝ}
open Ascend (Base vertex)
open Ascend.Basin (Mark)
open Ascend.Basin.Vale (Pin wind straight steering)
variable {d:Base} {a:Patch→Plane} {i:ℝ}

def back (m:Plane) (U:Plane→ℝ) (x:Plane):=U (x+m)
def fare (p:Params) (a:Patch→Plane) (m:Plane) (d:Base) :=
  bracket (central p m) (fun _=>speedM a p d)
def clasp (a:Patch→Plane) (m:Plane) (d:Base) (U:Plane→ℝ) (p:Params) (x:Plane):=
  back m U x+1*fare p a m d x
theorem fare_reg (p:Params) (a:Patch→Plane) (m:Plane) (d:Base):ContDiff ℝ 2 (fare p a m d):=by
  unfold fare bracket wedge vel hom;fun_prop
theorem back_der (h:DifferentiableAt ℝ U (x+m)):fderiv ℝ (back m U) x=fderiv ℝ U (x+m):=by
  have he:=h.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜:=ℝ) x).add_const m)
  exact he.fderiv
theorem speed_eq (h:p.field.eval m=0) (x:Plane):vel (central p m) x=p.field.eval (x+m):=by
  have he:=centered h (x+m)
  rwa [add_sub_cancel_right,field_eval] at he
theorem correction (ha:Pin p m a) (hm:p.field.eval m=0) (hv:ContDiffAt ℝ 2 U (x+m)):
    fee (central p m) (slopeK a p d) (clasp a m d U p) x=
      wedge (delta p d (x+m)) (p.field.eval (x+m))+op (model p) U (x+m):=by
  have hu:=hv.differentiableAt (by norm_num)
  have hr:DifferentiableAt ℝ (back m U) x:=hu.comp x (differentiableAt_id.add_const m)
  have ht:DifferentiableAt ℝ (fare p a m d) x:=(fare_reg ..).contDiffAt.differentiableAt (by norm_num)
  have he:tr (central p m) x=tr (model p) (x+m):=by rw [←trace_jac,←trace_jac,shift_jac]
  have hx:vel (model p) (x+m)=p.field.eval (x+m):=(field_eval ..).symm
  unfold clasp;rw [fee,op_sum hr ht,one_mul,fare,bracket_eq (differentiableAt_const _),
    op,back_der hu,op,he,slope_vel ha,pull, speed_eq hm x,hx]
  simp [wedge,back];ring

theorem Raw.toFormula (w:Raw p m s d) (ha:Pin p m a) (hm:p.field.eval m=0) (hs:Tip p s):
    Formula p m s (slopeK a p d) (clasp a m d w.U p) w.b:=by
  refine ⟨?_,?_,?_,w.endpt,w.fall,w.value,w.fine⟩
  · simp [clasp,back,fare,bracket,wedge,speed_eq hm,hs.2.1,w.zero]
  · intro z hz
    exact ((w.smooth _ hz).comp z (contDiffAt_id.add contDiffAt_const)).add
      (contDiffAt_const.mul (fare_reg ..).contDiffAt)
  intro z hz
  rw [correction ha hm (w.smooth _ hz)];exact w.bill _ hz
end Transfer
end Chambers.Crest