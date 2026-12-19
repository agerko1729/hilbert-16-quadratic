import JettyMotion261
import JettyBeyond261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Jetty
open FourCycles Saddle Restoration Confinement One.Stable
open Ascend Ascend.Basin
open Bautin (model)
variable {p:Params} {m:Plane} {x y L I J:ℝ}
open Ascend.Basin.Peak (tail tail_le)
open Vale (Pin Core Above)
variable {a:Patch→Plane}
namespace Arrival
open Crest.Transfer (Input first step advance)
variable (w:Arrival p)
theorem nonpos (hq:w.chart.q<0) (ht:w.chart.field.trace w.src<0) (hx:0<x)
    (hh:∀ t∈Ioc 0 x,HasRay w.chart.field w.src t):δ w.chart w.src x≤0:=by
  have h:=w.strong ht
  rcases lt_or_ge w.c x with hc|hc
  · exact w.last h.ray.pos hc hh
  obtain ⟨J,hcJ,hj⟩:=w.fence ht
  by_contra! hn
  obtain ⟨L,R,hL,hl,_,hv,_,_⟩:=sink_window h ht hx hc
  apply w.no_curl (L:=L) (I:=x) hq hcJ
  exact ⟨w.zero,w.upper,ht,hl,hc.trans_lt hcJ,fun t hs=>hj.2.1 t ⟨hL.trans_le hs.1,hs.2⟩,hv,hn,hj.2.2⟩
theorem flat (hq:w.chart.q<0) (ht:w.chart.field.trace w.src<0) (hc:Cross w.chart w.src x):
    deriv (δ w.chart w.src) x=0:=by
  obtain ⟨L,R,hL,hl,hr,_,_,hv⟩:=sink_window hc ht hc.ray.pos le_rfl
  have h:IsLocalMax (δ w.chart w.src) x:=by
    rw [IsLocalMax,IsMaxFilter,show δ w.chart w.src x=0 from sub_eq_zero.mpr hc.fix]
    filter_upwards [Ioo_mem_nhds hc.ray.pos hr] with t hs
    exact w.nonpos hq ht hs.1 (fun _ hu=>hv _ ⟨hu.1,hu.2.trans hs.2.le⟩)
  exact h.deriv_eq_zero
theorem event (hq:w.chart.q<0) (ht:w.chart.field.trace w.src<0):neutral (model w.chart):=by
  have h:=w.strong ht
  obtain ⟨G,_,hr⟩:=h.ray.orbit w.zero h.fix
  have hd:=w.flat hq ht h
  rw [δ,delta_eq h.ray w.zero,sub_eq_zero] at hd
  apply (Return.neutral_iff_return _).mpr
  rw [model_field];exact ⟨G,_,_,hr,hd⟩
end Arrival
end Chambers.Jetty