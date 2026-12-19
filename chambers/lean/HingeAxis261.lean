import HingeWave261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {p:Raw} {x y r:ℝ}
open Wheel (Guard RegularRim inner rim)
open Wheel.Wash (peg circle recenter)
open FourCycles Confinement One.Stable
variable {K G:Set Plane}
open Ascend (hits)
open Rock (D Switch)
open Ascend.Basin.Vale (passes passage)
variable {l a b u:ℝ}
def pole:Plane:=(-1,0)
def Axis (f:Coeff):=(0:Plane)∈(field f).good ∧ vel f pole=0 ∧ 0<(jac f 0).1.2
def back (f:Coeff):=reflect ((-1:ℝ) • f)
theorem flip_zero:flipY 0=0:=by simp [flipY]
theorem flip_launch (x:ℝ):flipY (launch 0 x)=launch 0 x:=by simp [launch,flipY]
theorem twice (f:Coeff):back (back f)=f:=by simp [back,reflect_neg,reflect_twice]
theorem back_vel (f:Coeff) (v:Plane):vel (back f) (flipY v)= -flipY (vel f v):=by
  rw [back,vel,reflect_hom,smul_hom]
  simp [flipY,vel]
theorem Axis.zero (h:Axis f):vel f 0=0:=(field_eval ..).symm.trans h.1.1
theorem Axis.line (h:Axis f) (x:ℝ) (hx:0<x):0<((field f).eval (launch 0 x)).2:=by
  have h₀:=congrArg Prod.snd h.zero
  have h₁:=congrArg Prod.snd h.2.1
  have h₂:=h.2.2
  rw [field_eval]
  simp [vel,hom,pole,jac,launch] at *
  rw [h₀,show f 9=f 7 by linarith only [h₀,h₁]]
  positivity
theorem Axis.mirror (h:Axis f):Axis (back f):=by
  have hd:=h.1.2;rw [field_trace,field_det] at hd
  have ha:flipY pole=pole:=by simp [pole,flipY]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rw [field_eval,←flip_zero,back_vel,h.zero,flip_zero,neg_zero]
  · rw [field_trace,field_det,←flip_zero,back,reflect_tr,reflect_det,smul_tr,smul_det]
    simpa using hd
  · rw [←ha,back_vel,h.2.1,flip_zero,neg_zero]
  simpa [jac,back,reflect] using h.2.2
theorem mirror_turns (h:Wheel.Turns f g):Wheel.Turns (back g) (back f):=by
  intro u
  have he:flipY (flipY u)=u:=by simp [flipY]
  rw [←he,back_vel,back_vel]
  rcases h (flipY u) with h|h
  · left;rw [h.1,h.2,flip_zero,neg_zero];exact ⟨rfl,rfl⟩
  right;unfold Affine.wedge flipY at *;simp at *;linarith only [h]
theorem horizon (f:Coeff):recenter f 0=f:=by
  have h:Pushes Id2 (-(0:Plane)) f (recenter f 0):=Wheel.Wash.shift
  rw [h.unique (change_spec _ _ _ h.nonsingular),neg_zero,change_id]
theorem circle_zero (G:Set Plane):circle 0 G=G:=by simp [circle]
theorem Axis.bay (h:Axis f) (h':Axis g) (hk:Wheel.Turns f g)
    (hg:(field f).PeriodicOrbit G) (hs:Surrounds G 0):Wheel.Wash.Bay (field g) 0 G:=by
  have hf:=guard h.1 h.2.2 hg hs
  rw [horizon,circle_zero] at hf
  refine ⟨h'.1,h'.line,f,recenter g 0,rfl,hf,Wheel.Wash.rotor h'.1 h'.2.2,?_,?_⟩
  · rw [horizon];exact hk.enters (RegularRim.of_orbit hg)
  rw [horizon];exact hk.pull hf (RegularRim.of_orbit hg)

end Chambers.Hinge
