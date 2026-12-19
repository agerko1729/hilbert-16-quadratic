import CrestSpread261
import CrestPoint261
import CrestLine261
import CrestBend261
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

abbrev Stage:=(Chart×Plane)×(Coeff×ℝ)
def start (p:Params) (m s:Plane) (k:Coeff):Stage:=(((code p,m),s),(k,0))
def past (w:Stage):Coeff:=mid w.1.1
def next (w:Stage):Coeff:=past w+w.2.2 • w.2.1
theorem past_cont:Continuous past:=mid_cont.comp continuous_fst.fst
theorem next_cont:Continuous next:=past_cont.add (continuous_snd.snd.smul continuous_snd.fst)
@[simp] theorem beginning (p:Params) (m s:Plane) (k:Coeff):past (start p m s k)=central p m:=rfl
@[simp] theorem next_start (p:Params) (m s:Plane) (k:Coeff):next (start p m s k)=central p m:=by
  rw [next,beginning];simp [start]

abbrev Key:=Plane×ℝ
abbrev State:=Stage×Key
def left (w:State):=vel (next w.1) w.2.1
theorem flow_cont:Continuous (fun w:Coeff×Plane=>vel w.1 w.2):=by unfold vel hom;fun_prop
theorem left_cont:Continuous left:=flow_cont.comp ((next_cont.comp continuous_fst).prodMk continuous_snd.fst)
namespace Bend
variable (d:Bend)
def image (w:State):=d.R w.1.2.2 w.2.1
def speed (w:State):=vec (form w.1.1.1.1) w.1.1.2 (d.image w+w.1.1.1.2) w.2.2
def height (w:State):=high w.1.1.1.2 w.1.1.2 (d.image w)
def shift (w:State):=width w.1.1.1.2 w.1.1.2 (d.image w)
def force (w:State):=d.slide (past w.1) w.1.2.1 w.1.2.2 w.2.1
def pressure (w:State):=d.effect (past w.1) w.1.2.1 w.1.2.2 w.2.1
theorem image_cont:Continuous d.image:=d.contR.comp (continuous_fst.snd.snd.prodMk continuous_snd.fst)
theorem speed_cont:Continuous d.speed:=by
  have hx:Continuous (fun w:State=>d.B w.2.1):=d.cont.comp continuous_snd.fst
  unfold speed vec form a b image R;fun_prop (disch:=assumption)
theorem height_cont:Continuous d.height:=by
  have hx:Continuous (fun w:State=>d.B w.2.1):=d.cont.comp continuous_snd.fst
  unfold height high image R;fun_prop (disch:=assumption)
theorem shift_cont:Continuous d.shift:=by
  have hx:Continuous (fun w:State=>d.B w.2.1):=d.cont.comp continuous_snd.fst
  unfold shift width image R;fun_prop (disch:=assumption)
theorem force_cont:Continuous d.force:=by
  have hg:Continuous (fun w:State=>past w.1):=past_cont.comp continuous_fst
  have hx:Continuous (fun w:State=>d.B w.2.1):=d.cont.comp continuous_snd.fst
  unfold force slide act jac vel hom;fun_prop (disch:=assumption)
theorem pressure_cont {w:State} (h:ContDiffAt ℝ 1 d.B w.2.1):ContinuousAt d.pressure w:=by
  have hu:ContinuousAt (fun v:State=>fderiv ℝ d.B v.2.1) w:=
    (h.continuousAt_fderiv (by norm_num)).comp_of_eq continuousAt_snd.fst rfl
  exact d.force_cont.continuousAt.add (hu.clm_apply left_cont.continuousAt)

def stripe (w:State):=0≤d.height w ∧ d.shift w=d.height w*w.2.2 ∧
  vel (past w.1) (d.image w)=d.height w • d.speed w
theorem closed_stripe:IsClosed {w | d.stripe w}:=
  (isClosed_le continuous_const d.height_cont).inter
    ((isClosed_eq d.shift_cont (d.height_cont.mul continuous_snd.snd)).inter
    (isClosed_eq (flow_cont.comp ((past_cont.comp continuous_fst).prodMk d.image_cont)) (d.height_cont.smul d.speed_cont)))
end Bend
end Chambers.Crest