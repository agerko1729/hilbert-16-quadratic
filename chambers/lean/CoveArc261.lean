import CoveAnalytic261
import CovePressure261

/-! The actual compact saddle trajectories
    satisfy the mechanical pressure hypotheses. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Cove
open FourCycles
variable {v:Site} {m:Plane} {p:Params} {z:ℝ}
open ChamberAffineAct (Pz)
variable {b:Plane} (c:Link b) (h:Chart b)
def pace (t:ℝ):=scale b (c.z t)
def rate (t:ℝ):=pace c t*(ChamberAffineAct.G b.1 (height c t)-Pz b.1 (height c t))
def weight (t:ℝ):=Real.exp (∫ u in (0:ℝ)..t,rate c u)
include h
theorem paced {m:Plane} (hm:coordX b m<1):ContinuousAt (scale b) m:=
  (h.smooth hm).2.continuousAt.comp (f:=fun m:Plane=>(b,m)) (continuousAt_const.prodMk continuousAt_id)
theorem continuous_rate:Continuous (rate c):=by
  rw [continuous_iff_continuousAt]
  intro t
  have hs:ContinuousAt (pace c) t:=(paced h (xsmall c h t)).comp (c.ode t).continuousAt
  have hy:ContinuousAt (height c) t:=(rates c h t).1.continuousAt
  have hz:= (side c h t).1
  have hp:0<height c t+b.1:=by linarith only [hz]
  have hc:ContinuousAt (Pz b.1) (height c t):=by unfold Pz ChamberHermite.S;fun_prop (disch:=positivity)
  exact hs.mul (((ChamberAffineAct.dz_G hz).continuousAt.sub hc).comp hy)
theorem pumping (t:ℝ):HasDerivAt (weight c) (rate c t*weight c t) t:=by
  have hc:=continuous_rate c h
  have hd:HasDerivAt (fun t=>∫ u in (0:ℝ)..t,rate c u) (rate c t) t:=intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable _ _) hc.measurable.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  exact hd.exp.congr_deriv (mul_comm ..)
def arc:ChamberAffineSlow.Arc b.1 (K b) where
  range:=⟨h.1.1.1,h.1.1.2⟩
  z:=height c
  v:=pulse c
  w:=weight c
  κ:=pace c
  kp:=positive_scale c h
  side:=side c h
  vp:=positive_pulse c h
  wp _:=Real.exp_pos _
  dx t:=(rates c h t).1
  dy t:=(rates c h t).2
  dw:=pumping c h
theorem ray {l:Filter ℝ} (he:Tendsto c.z l (𝓝 (top c))):(arc c h).Ray l (scale b (top c)):=by
  have hp:=end_side c h
  have hv:0<G b (top c):=div_pos h.kp (sub_pos.mpr hp.1)
  exact ⟨h.scaled hp.1 (add_pos h.pos c.top),hv.trans_eq hp.2.2,(ends c h he).1,(ends c h he).2,
    (paced h hp.1).tendsto.comp he⟩
end Chambers.Sct.Jump.Shoal.Cove
