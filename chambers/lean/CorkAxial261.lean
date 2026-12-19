import CorkRail261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet.Bow
def backStep (t:ℝ):Coeff:=![0,-t,-1,1/2,41/20,1,0,1,-t,0,1,0]
def invertX:Matrix2:=((-1,0),(0,1))
theorem stepPush:Pushes invertX 0 ((-1:ℝ) • Wheel.bias pole t) (backStep t):=by
  apply Binest.push_vel (by simp [invertX,determinant,wedge])
  intro p;ext <;> simp [invertX,act,pole,rail,backStep,Wheel.bias,vel,hom]<;>ring
theorem steps (ht:0<t):noPair (Wheel.bias pole t):=by
  have hv:Sct.Face (backStep t):=by
    apply horizontal <;> simp [backStep,vel,hom,ht] <;>norm_num
  have hn:Bridge.dual (backStep t)≠0:=by
    simp [Bridge.dual,Bridge.larger,Node.Elliptic.key,backStep];norm_num
  have hc:(project (backStep t)).q=1/2:=by rw [hv.coefs.1];simp [backStep]
  have hh:Sct.shallow (backStep t):=by
    intro _ w
    apply weakBound.excludes
    right;left
    change 1/3 < (project (backStep t)).q
    rw [hc];norm_num
  have hw:=bounded_pair hv hn hh (by simp [vel,hom,backStep]) (by simp [tr,backStep];linarith only [ht])
  have he:=noPair_pull (stepPush (t:=t)).conjugacy (by change act _ 0+0=0;simp [act_zero]) hw
  exact noPair_pull (clockChange _ _ (by norm_num)) rfl he
theorem thinner:Lagoon.Thin pole:=by
  have hv:Tendsto (Wheel.bias pole) (𝓝[>] (0:ℝ)) (𝓝 pole):=by simpa only [one_mul] using bias_limit pole 1
  filter_upwards [self_mem_nhdsWithin,hv.eventually (Zeros.leading_persists port.hl),hv.eventually (Zeros.simple_persists port.hl simple),
    hv.eventually (nearby port.hl simple port.positive)] with d hd hl hs hh
  exact ⟨hl.1,hs,hh.2,fun hf=>hf.self_of_nhds (by simpa only [tilt_base] using steps hd)⟩
open FourCycles.Focus.General (mode original)
theorem framePole:mode (field pole) 0=⟨1/2,-41/20,1,0,1,0⟩:=by
  have he:FourCycles.Confinement.freq (field pole) 0=1:=by rw [FourCycles.Confinement.freq,field_det,monic.2.2];simp
  have hr:FourCycles.Focus.General.R (field pole) 0=0:=by simp [FourCycles.Focus.General.R,field,pole,rail,FourCycles.Poly.dx]
  have hk:FourCycles.Focus.General.K (field pole) 0=1:=by rw [FourCycles.Focus.General.K,he];simp [field,pole,rail,FourCycles.Poly.dx]
  unfold mode
  simp only [FourCycles.Focus.General.poly,FourCycles.Focus.General.wave,FourCycles.Focus.General.frame,FourCycles.Focus.General.back,he,hr,hk]
  simp [original,field,pole,rail];norm_num
theorem negative:Hopf.first pole 0<0:=by rw [Hopf.first,framePole,FourCycles.Focus.General.D4_formula];norm_num
theorem ready:Hopf.available pole:=
  Node.Elliptic.clean_available (thinner.clean port monic.2.1 negative) negative
end Sheet.Bow
end Chambers.Sct.Inlet
