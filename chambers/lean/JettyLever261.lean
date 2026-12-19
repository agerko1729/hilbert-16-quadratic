import AscendValeLever261
import StrandLink261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Ascend.Basin.Vale
open FourCycles One.Stable
open ChamberTimeIntegral (Column)
open ChamberEndpointVariation (move inner outer)
open Chambers.Sct.Jump.Wire (vector)
open Motion
variable {p:Params} {m:Plane} {r₀ c:ℝ} {a:Patch→Plane} {Γ:Orbit} {P:ℝ→ℝ}
  {k:ChamberRight.Homoclinic p} {X:Column}
def force (X:Column):Base:=(X.A,X.e,X.j)
theorem actual (v:Patch) (X:Column) (t:ℝ):straight (force X) (v,t)=Sct.Jump.Wire.walk v X t:=by
  ext <;>simp [straight,Sct.Jump.Wire.walk,vector,force]
theorem rate_at (ha:Pin p m a) (hc:Cross p m c) (X:Column):
    HasDerivAt (Sct.Jump.Wire.Period.radius p (a ∘ Sct.Jump.Wire.walk (code p) X) X c) (lever p a c (force X)) 0:=by
  let d:=force X
  have he : fixed a p (base p)=m := ha.point
  have hv : Cross p (fixed a p (base p)) c := he.symm ▸ hc
  have hD : DifferentiableAt ℝ (gapD p (fixed a p)) (c,base p) :=
    (regular_ray (fit_reg p).contDiffAt.analyticAt (fixed_reg ha) hv.ray hv.zero).1.differentiableAt
  have hw := (hasDerivAt_const (0:ℝ) c).prodMk (Duets.OneEach.L_rate d (base p) 0)
  have hu : HasDerivAt (fun t=>echo a (c,straight d (code p,t))) (lever p a c d) 0 :=
    hD.hasFDerivAt.comp_hasDerivAt_of_eq 0 hw (by simp)
  apply hu.congr_of_eventuallyEq
  filter_upwards [] with t
  rw [actual]
  change Confinement.delta (ChamberEndpointVariation.move p X t).field _ _=Confinement.delta (Sct.Jump.decode (Sct.Jump.Wire.walk (code p) X t)).field _ _
  rw [Sct.Jump.Wire.walk_eq];rfl
theorem positive_at (ha:Pin p m a) (hc:Cross p m c) (u:ChamberLoopGeometry.Data Γ k) (hs:FourCycles.launch m c∈Γ)
    (hr:ReturnAt p.field Γ P r₀) (hn:deriv P r₀=1)
    (he:0<ChamberEndpointVariation.inner u X):0<lever p a c (force X):=by
  obtain ⟨s,hs⟩:=u.same.symm ▸ hs
  let M:=a ∘ Sct.Jump.Wire.walk (code p) X
  have hz:M 0=m:=by simp [M,ha.point]
  have hq:ContDiffAt ℝ 2 (Sct.Jump.Wire.walk (code p) X) 0:=by unfold Sct.Jump.Wire.walk;fun_prop
  have hd:ContDiffAt ℝ 2 M 0:=by
    have hm:AnalyticAt ℝ a (Sct.Jump.Wire.walk (code p) X 0):=by simpa using ha.smooth
    exact hm.contDiffAt.comp 0 hq
  obtain ⟨T,⟨b⟩⟩:=Sct.Jump.Wire.Period.build (u:=u) (s:=s) (M:=M) (x:=c) (by rwa [hz]) hd
    (by rw [hz];exact hc.zero) (by rw [hz];exact hc.ray) (by rw [hz];exact hc.fix) X
  have hv:0<ChamberTimeIntegral.orbit u X:=(div_pos_iff_of_pos_right u.d.bottom).mp he
  rw [b.derivative (rate_at ha hc X) hr hn,hs] at hv
  exact pos_of_mul_pos_left (pos_of_mul_pos_right hv (Real.exp_pos _).le)
    (Variation.launch_positive hc.zero hc.pos hc.ray.pos).le
end Chambers.Ascend.Basin.Vale