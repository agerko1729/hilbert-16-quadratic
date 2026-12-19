import JettyRim261
import CrestMotion261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Jetty
open FourCycles (Params launch markRay rayReturn)
open FourCycles.Confinement (HasRay)
open Wheel Lag Lift
variable {f g:Coeff} {m:Plane} {S K:Set Plane} {D J d:ℝ} {z:ℝ→Space}
open Ascend.Basin (Area Patch code form)
open Ascend.Basin.Turn (central)
variable {p:Params} {r:ℝ}
open Ascend.Basin (Index δ)
open Ascend.Basin.Vale (Core Above Pin)
open FourCycles.One.Stable (Cross)
open Bautin (model)
variable {a:Patch→Plane}
theorem reach (h:Area p) (hm:m∈p.field.good) (hy:0<m.2) (hs:SimpleZeros (model p)) (ht:p.field.trace m<0)
    (hJ:Core p m J) (hg:Guard (central p m) K) (hk:Separate (central p m) K):
    ∃ D>J,∀ᶠ d in 𝓝[>] (0:ℝ),Prior (field (bias (central p m) d)) 0 D:=by
  obtain ⟨R,hR,hi⟩:=beyond hg hk hJ.1 (fun t hv=>(Ascend.Basin.Turn.carry hm.1 (hJ.2.1 t hv)).1)
  have hv:=Ascend.Basin.area_eigen hm.1
  let f:=central p m
  have hr:Rise (field f) 0:=by
    intro x hx
    rw [←Ascend.Basin.Turn.launch_shift m x,Ascend.Basin.Turn.centered hm.1]
    exact Lag.updraft hm.1 hy x hx
  have hrr (d:ℝ):Rise (field (bias f d)) 0:=by
    intro x hx;rw [field_eval,bias_vel]
    have hu:=hr x hx
    simpa [field_eval,launch] using hu
  have hx:tr (bias f 0) 0<0:=by rw [bias_zero,←field_trace,hv.1];exact ht
  have hy':0<det (bias f 0) 0:=by rw [bias_zero,←field_det,hv.2];exact FourCycles.good_det hm
  have h₁:Continuous (fun t=>tr (bias f t) 0):=by unfold tr bias;fun_prop
  have h₂:Continuous (fun t=>det (bias f t) 0):=by
    have hv:=bias_cont f
    unfold det;fun_prop
  refine ⟨R,hR,?_⟩
  have hh:=Ascend.Basin.centered_finite hm.1 h.infinity hs
  filter_upwards [eventually_mem_nhdsWithin,hh.filter_mono nhdsWithin_le_nhds,
    (h₁.continuousAt.eventually_lt_const hx).filter_mono nhdsWithin_le_nhds,
    (h₂.continuousAt.eventually_const_lt hy').filter_mono nhdsWithin_le_nhds] with d hd hh h₁ h₂
  exact earlier hg hd hh h₂ h₁ (hrr d) (hJ.1.trans hR).le hi
end Chambers.Jetty