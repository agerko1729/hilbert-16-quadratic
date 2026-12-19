import ReefJets261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Reef
open Offset (Raw)
variable {q B C d τ:ℝ}
open FourCycles.Confinement (Signed ZeroTrace HasRay LyapOrder)
variable {z:Space} {w:Site} {i:Kind}
namespace Lens
open RootsChart
def line (z:Space) (a:ℝ):Arg:=(((z,a),0),0)
theorem reg_line:ContDiff ℝ ω (line z):=by unfold line;fun_prop
theorem advance (h:Home z) (ha:Away z) (H:Guide z):deriv (fun t=>pitch (gap H) (line z t)) 0≠0:=by
  let v:ℝ→Site:=fun t=>(z,t,0)
  let A:=fun t:ℝ=> -(T z*W z)*Hopf.pref (eye (v t)) 2/
    (u (v t)*size (v t)*Real.sqrt (height (v t))*8*factorT (gap H) (line z t))
  have h₁:0<height (v 0):=h.large
  have h₂:0<size (v 0):=h.pos
  have h₃:u (v 0)≠0:=h.nz
  have h₄:0<factorT (gap H) (line z 0):=riseT h H
  have hh:0<Hopf.pref (eye (v 0)) 2:=Hopf.pref_pos _ _ h.flat
  have hn:A 0≠0:=by
    unfold A
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero h.speed.ne' ha.1)) hh.ne') (by positivity)
  have hA:DifferentiableAt ℝ A 0:=by
    have hz:scale (v 0)≠0:=h.factor.ne'
    have hu:DifferentiableAt ℝ (fun t=>u (v t)) 0:=by unfold u v;fun_prop
    have hs:DifferentiableAt ℝ (fun t=>size (v t)) 0:=by unfold size u v;fun_prop
    have hg:DifferentiableAt ℝ (fun t=>height (v t)) 0:=
      hs.div (by unfold scale u v;fun_prop) hz
    have ht:DifferentiableAt ℝ (fun t=>factorT (gap H) (line z t)) 0:=
      ((M_smooth (smooth h H) 1).differentiableAt (by decide)).comp (f:=line z) 0 (reg_line.differentiable (by simp) 0)
    have he:DifferentiableAt ℝ (fun t=>Hopf.pref (eye (v t)) 2) 0:=by
      simp only [Hopf.pref,eye,FourCycles.Confinement.turnTime,FourCycles.Confinement.freq,field_det,area]
      fun_prop (disch:=positivity)
    unfold A;fun_prop (disch:=positivity)
  have hv:Tendsto v (𝓝 0) (𝓝 (axis z)):=(show Continuous v from by unfold v;fun_prop).tendsto _
  have hp:(fun t=>pitch (gap H) (line z t)) =ᶠ[𝓝 0] (fun t=>t*A t):=by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually (jets h ha H),hv.eventually h.stable]
      with t hg hv
    change Pulse (gap H) ((z,t),0)/factorT (gap H) (line z t)=t*A t
    have hg:Pulse (gap H) ((z,t),0)=Hopf.pref (eye (v t)) 2*Hopf.first (G (v t)) mark/8:=hg.2
    rw [hg,hv.offset rfl]
    unfold A
    simp only [v,div_eq_mul_inv,mul_inv_rev];ring
  have hg:HasDerivAt (fun t=>t*A t) (A 0) 0:=by simpa using (hasDerivAt_id' (0:ℝ)).fun_mul hA.hasDerivAt
  rwa [(hg.congr_of_eventuallyEq hp).deriv]
end Lens
end Chambers.Rock.Reef