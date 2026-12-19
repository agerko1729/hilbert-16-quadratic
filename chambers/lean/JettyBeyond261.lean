import JettyArrival261
import JettyStable261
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
theorem last (hc:0<w.c) (hj:w.c<J) (hg:∀ t∈Ioc 0 J,HasRay w.chart.field w.src t):
    δ w.chart w.src J≤0:=by
  obtain ⟨a,ha⟩:=w.graph
  have hv:=w.here.eventually (band w.range.toIndex ha w.zero (L:=w.c/2)
    (fun t ht=>hg t ⟨(half_pos hc).trans_le ht.1,ht.2⟩))
  have ht:=((Vale.echo_cont w.range.toIndex ha w.zero (hg _ ⟨hc.trans hj,le_rfl⟩)).tendsto.comp w.here)
  rw [ha.point,form_code] at ht
  refine le_of_tendsto ht ?_
  filter_upwards [hv,w.pointed ha,w.radius.eventually (Ioo_mem_nhds (half_lt_self hc) hj)] with n hv he hh
  rw [form_code,he] at hv
  simp only [Function.comp_apply,form_code,he]
  exact ((w.nests n).outside hh.2 (fun t ht=>hv t ⟨hh.1.le.trans ht.1,ht.2⟩)).le
theorem fence (ht:w.chart.field.trace w.src<0):
    ∃ J>w.c,Core w.chart w.src J:=by
  have h:=w.strong ht
  obtain ⟨_,J,_,_,hj,_,hn,hr⟩:=sink_window h ht h.ray.pos le_rfl
  exact ⟨J,hj,h.ray.pos.trans hj,hr,lt_of_le_of_ne (w.last h.ray.pos hj hr) hn⟩
end Arrival
end Chambers.Jetty