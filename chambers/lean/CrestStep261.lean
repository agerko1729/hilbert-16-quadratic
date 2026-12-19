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
abbrev Input:=(Patch×Base)×ℝ

def step (v:Input):Patch:=v.1.1+v.2 • (0,v.1.2)
theorem step_reg:ContDiff ℝ 2 step:=by unfold step;fun_prop
@[simp] theorem step_base (v:Patch×Base):step (v,0)=v.1:=by simp [step]
def diff (a:Patch→Plane) (v:Input):Coeff:=fun i=>RootsChart.cut
  (fun z:Input=>heart a (step z) i) (fun _=>0) v
theorem delta_eq (a:Patch→Plane) (v:Input):heart a (step v)=heart a v.1.1+v.2 • diff a v:=by
  funext i
  have h:=RootsChart.uncut (fun z:Input=>heart a (step z) i) v 0
  simp only [step_base,sub_zero] at h
  exact h
def first (p:Params) (d:Base):Input:=((code p,d),0)
theorem diff_reg (ha:Pin p m a):ContinuousAt (diff a) (first p d):=by
  have hh:ContDiffAt ℝ 2 (fun z:Input=>heart a (step z)) (first p d):=by
    have h:=heart_reg ha
    rw [show code p=step (first p d) from (step_base (code p,d)).symm] at h
    exact h.comp _ step_reg.contDiffAt
  apply continuousAt_pi.mpr
  intro i
  have hg:=contDiffAt_pi.mp hh i
  exact (RootsChart.cut_one (u:=0) hg hg).continuousAt
theorem diff_base (ha:Pin p m a):diff a (first p d)=slopeK a p d:=by
  have hh:=((heart_reg ha).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (line_rate p d) (line_zero p d).symm
  funext i
  change dslope (fun t=>heart a (line p d t) i) 0 0=_
  rw [dslope_same]
  exact (hasDerivAt_pi.mp hh i).deriv
def scene (a β:Patch→Plane) (v:Input):Stage:=(((v.1.1,a v.1.1),β v.1.1),(diff a v,v.2))
theorem change_scene {β:Patch→Plane} (ha:Pin p m a) (hb:Pin p s β):
    Tendsto (scene a β) (𝓝 (first p d)) (𝓝 (Crest.start p m s (slopeK a p d))):=by
  have hv:ContinuousAt (fun v:Input=>v.1.1) (first p d):=by fun_prop
  have hc:ContinuousAt (scene a β) (first p d):=
    ((hv.prodMk (ha.smooth.continuousAt.comp_of_eq hv rfl)).prodMk (hb.smooth.continuousAt.comp_of_eq hv rfl)).prodMk
    ((diff_reg ha).prodMk continuousAt_snd)
  have he:scene a β (first p d)=Crest.start p m s (slopeK a p d):=by
    rw [scene,diff_base ha];simp [first,Crest.start,ha.point,hb.point]
  rw [←he];exact hc.tendsto
end Transfer
end Chambers.Crest