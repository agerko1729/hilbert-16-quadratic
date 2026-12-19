import BeaconOrbit261
import BeaconRank261
import JettyLever261

open Set Filter Function MeasureTheory FourCycles
open ChamberPressure ChamberLoopBarrier ChamberNegativeRank
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Beacon
open ChamberNegativeAction (Range)
variable {f g:Branch} {p:Params} {q y x l u A h e s t:ℝ} {w:ℝ→ℝ}
open Ascend Ascend.Basin Ascend.Basin.Vale
open FourCycles.One.Stable (Cross)
open Sct.Jump.Wire.Fresh (walk vector)
open Sct.Jump.Wire.Flex (Panel)
open ChamberRight (Homoclinic)
open ChamberLoopGeometry (Data)
open BeaconForce (Column word)
variable {c:Homoclinic p} {a:Patch→Plane} {Γ:Orbit} {m:Plane} {P:ℝ→ℝ}

def input (p:Params) (a:Patch→Plane) (x:ℝ):Patch→L[ℝ]ℝ :=
  (fderiv ℝ (echo a) (x,code p)).comp (ContinuousLinearMap.inr ℝ ℝ Patch)

theorem rate_in (hp:Index p) (ha:Pin p m a) (hc:Cross p m x) (X:Column):
    HasDerivAt (Sct.Jump.Wire.Fresh.radius p (a ∘ walk (code p) X) X x)
      (input p a x (vector X)) 0:=by
  have he:=(echoes hp ha hc.zero hc.ray).1.differentiableAt
  have hd:=(hasDerivAt_const (0:ℝ) x).prodMk (Sct.Jump.Wire.Fresh.walk_deriv (code p) X)
  have hu:=he.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (by simp)
  apply hu.congr_of_eventuallyEq
  filter_upwards [] with t
  change Confinement.delta (BeaconForce.move p X t).field _ _=Confinement.delta (Sct.Jump.decode (walk (code p) X t)).field _ _
  rw [Sct.Jump.Wire.Fresh.walk_eq];rfl

theorem original (hp:Index p) (ha:Pin p m a) (hc:Cross p m x) (X:ChamberTimeIntegral.Column):
    input p a x (Sct.Jump.Wire.vector X)=lever p a x (force X):=by
  have he:=(echoes hp ha hc.zero hc.ray).1.differentiableAt
  have hd:=(hasDerivAt_const (0:ℝ) x).prodMk (Sct.Jump.Wire.walk_deriv (code p) X)
  have hu:=he.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (by simp)
  apply hu.unique
  apply (rate_at ha hc X).congr_of_eventuallyEq
  filter_upwards [] with t
  change Confinement.delta (Sct.Jump.decode (Sct.Jump.Wire.walk (code p) X t)).field _ _=Confinement.delta (ChamberEndpointVariation.move p X t).field _ _
  rw [Sct.Jump.Wire.walk_eq];rfl

theorem reading (hb:Sound q w) (X:Column):load q w (word X)=X.C*variance q w+X.e*mean q w+X.j*total q w:=by
  rw [show word X=(fun y=>X.C*y^2+X.e*y+X.j*1) by funext y;unfold word;ring]
  rw [hb.add (v:=fun y=>X.C*y^2+X.e*y) (k:=fun _=>X.j*1) (by intro y hy;fun_prop) (by intro y hy;fun_prop),
    hb.add (v:=fun y=>X.C*y^2) (k:=fun y=>X.e*y) (by intro y hy;fun_prop) (by intro y hy;fun_prop),
    Sound.mul (v:=fun y=>y^2),Sound.mul (v:=fun y=>y),Sound.mul (v:=fun _=>1),load_total]
  rfl

def evalRow (F:Patch→L[ℝ]ℝ) (q:ℝ) (w:ℝ→ℝ):= ∃ r> (0:ℝ),∀ X:Column,
    r*F (vector X)=X.C*variance q w+X.e*mean q w+X.j*total q w
theorem read_in (d:Data Γ c) (hp:Range p) (hi:Index p) (ha:Pin p m a) (hc:Cross p m x)
    (hs:FourCycles.launch m x∈Γ) (hr:ReturnAt p.field Γ P s) (hn:deriv P s=1):
    evalRow (input p a x) p.q d.orbit:=by
  obtain ⟨t,ht⟩:=d.same.symm ▸ hs
  let i:=ChamberBranches.orbit d hr hn zero_lt_one
  obtain ⟨k,hk,h⟩:=BeaconForce.periodic_of_pos (by linarith [hp.lower]) d hr hn i
  simp only [one_mul] at h
  have hh:Sound p.q d.orbit:=by simpa only [one_mul] using sound i hp
  have hx:0<(p.field.eval (d.L.z t)).2:=by rw [ht];exact Variation.launch_positive hc.zero hc.pos hc.ray.pos
  refine ⟨k*Sct.Jump.Wire.Period.weight d t*(p.field.eval (d.L.z t)).2,mul_pos (mul_pos hk (Real.exp_pos _)) hx,?_⟩
  intro X
  let M:=a ∘ walk (code p) X
  have hz:M 0=m:=by simp [M,ha.point]
  have hq:ContDiffAt ℝ 2 (walk (code p) X) 0:=by unfold Sct.Jump.Wire.Fresh.walk;fun_prop
  have hd:ContDiffAt ℝ 2 M 0:=by
    have hm:AnalyticAt ℝ a (walk (code p) X 0):=by simpa using ha.smooth
    exact hm.contDiffAt.comp 0 hq
  obtain ⟨T,⟨b⟩⟩:=Sct.Jump.Wire.Fresh.build (u:=d) (s:=t) (M:=M) (x:=x) (by rwa [hz]) hd
    (by rw [hz];exact hc.zero) (by rw [hz];exact hc.ray) (by rw [hz];exact hc.fix) X
  rw [←reading hh,←h X,b.derivative (rate_in hi ha hc X) hr hn]
  ring

theorem read_out (hp:Range p) (hs:p.saddleRange) (b:ChamberBranches.Bundle p w (p.A-c.M) (p.A+c.h) h)
    (H:Panel (code p) c):evalRow (fderiv ℝ H.gap (code p)) p.q w:=by
  have ht:=ChamberEndpointVariation.terminal hs b
  obtain ⟨k,hk,h⟩:=BeaconForce.unbounded_solo_of_pos (by linarith [hp.lower]) hs b
  have hz:=ChamberLoopGeometry.bottom c
  refine ⟨k*p.R (p.A-c.M),mul_pos hk hz,fun X=>?_⟩
  have he:fderiv ℝ H.gap (code p) (vector X)=BeaconForce.outer c X:=
    Sct.Jump.Wire.Fresh.measure H X (h X).1 ht
  rw [he,BeaconForce.outer,←reading (sound b hp),←(h X).2]
  field_simp

end Chambers.Rock.Beacon
