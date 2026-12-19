import CrestLift261
import BinestFlux261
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

def op (f:Coeff) (U:Plane→ℝ) (x:Plane):=fderiv ℝ U x (vel f x)-tr f x*U x
def fee (f k:Coeff) (U:Plane→ℝ) (x:Plane):=wedge (vel k x) (vel f x)+op f U x
def bracket (f:Coeff) (V:Plane→Plane) (x:Plane):=wedge (V x) (vel f x)
def pull (f:Coeff) (V:Plane→Plane) (x:Plane):=fderiv ℝ V x (vel f x)-act (jac f x) (V x)

theorem bracket_diff {V:Plane→Plane} (hv:DifferentiableAt ℝ V x) (f:Coeff):
    DifferentiableAt ℝ (bracket f V) x:=by
  have hh:DifferentiableAt ℝ (vel f) x:=by unfold vel hom;fun_prop
  exact (hv.fst.mul hh.snd).sub (hv.snd.mul hh.fst)

theorem rate {V:Plane→Plane} (hv:DifferentiableAt ℝ V x) (f:Coeff) (v:Plane):
    fderiv ℝ (bracket f V) x v=wedge (fderiv ℝ V x v) (vel f x)+wedge (V x) (act (jac f x) v):=by
  let z:=fun t:ℝ=>x+t • v
  have he:z 0=x:=by simp [z]
  have hd:HasDerivAt z v 0:=by simpa [z] using! ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  have hb:=((bracket_diff hv f).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd he.symm)
  have hu:=hv.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd he.symm
  have hf:=Binest.vel_rate f hd
  have ha:HasDerivAt (fun t=>(V (z t)).1) (fderiv ℝ V x v).1 0:=hu.fst
  have hc:HasDerivAt (fun t=>(V (z t)).2) (fderiv ℝ V x v).2 0:=hu.snd
  rw [he] at hf
  have hi:HasDerivAt (fun t=>(vel f (z t)).1) (act (jac f x) v).1 0:=hf.fst
  have hj:HasDerivAt (fun t=>(vel f (z t)).2) (act (jac f x) v).2 0:=hf.snd
  have hm:=hb.unique ((ha.fun_mul hj).sub (hc.fun_mul hi))
  rw [hm];simp [he,wedge];ring

theorem bracket_eq {V:Plane→Plane} (hv:DifferentiableAt ℝ V x) (f:Coeff):
    op f (bracket f V) x=wedge (pull f V x) (vel f x):=by
  rw [op,rate hv];simp [bracket,pull,wedge,act,jac,tr];ring

theorem Lifts.bill {d:Bend} (h:Lifts d f U x) (k:Coeff):
    wedge (d.effect f k 0 x) (vel f x)=fee f k U x:=by
  have he:bracket f d.B =ᶠ[𝓝 x] U:=h.2
  have hu:op f U x=op f (bracket f d.B) x:=by
    unfold op;rw [he.self_of_nhds,he.fderiv_eq]
  rw [fee,hu,bracket_eq (h.1.differentiableAt (by norm_num))]
  simp [Bend.effect,Bend.slide,wedge,pull];ring
theorem Lifts.near {d:Bend} (h:Lifts d f U x):∀ᶠ z in 𝓝 x,Lifts d f U z:=by
  filter_upwards [h.1.eventually (by simp),h.2.eventually_nhds] with y hy he
  exact ⟨hy,he⟩
end Transfer
end Chambers.Crest