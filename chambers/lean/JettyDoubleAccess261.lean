import JettyWeak261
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
open Vale (echo straight raise)
variable {d:Base} {u:ℝ}
theorem no_hit (hq:w.chart.q<0) (h:Cross w.chart w.src x):False:=by
  obtain ⟨R,hr,hret⟩:=larger_span h
  have hk:IsLocalMax (δ w.chart w.src) x:=by
    rw [IsLocalMax,IsMaxFilter,show δ w.chart w.src x=0 from sub_eq_zero.mpr h.fix]
    filter_upwards [Ioo_mem_nhds h.ray.pos hr] with t ht
    exact w.silent hq ht.1 (fun _ hu=>hret _ ⟨hu.1,hu.2.trans ht.2.le⟩)
  exact ((w.mark hq).1.rises (w.turns hq).1 h).ne' hk.deriv_eq_zero
theorem no_orbit (hq:w.chart.q<0) (G:Orbit):¬w.chart.field.PeriodicOrbit G:=by
  intro hG
  have hs:Surrounds G w.src:=(Corners.scope hq (w.range.negative_C hq) w.focus).surround hG
  obtain ⟨u,_,hu,he⟩:=launches hG hs
  have hr:=disk_return hG hs w.zero (horiz _) hu (he true) _ ⟨hu,le_rfl⟩
  have hv:=periodic_fixed hG hs w.zero (horiz _) hu (he true)
  exact w.no_hit hq ⟨w.zero,w.upper,hr,hv⟩
theorem lower_order (hq:w.chart.q<0):Hopf.first (model w.chart) w.src=0 ∧ Hopf.second (model w.chart) w.src<0:=by
  obtain ⟨hm,he⟩:=w.mark hq
  obtain ⟨hz,hs⟩:=w.turns hq
  rw [he];exact ⟨hz,hm.second hz hs⟩
end Arrival
theorem least_pair_access (hp:LeastSide p) (ht:p.field.trace m<0) (h:Corners.Loaded 2 (model p) m):
    ∃ w:Arrival p,w.chart.field.trace w.src=0 ∧ Hopf.first (model w.chart) w.src=0 ∧
      Hopf.second (model w.chart) w.src<0 ∧ (∀ G,¬w.chart.field.PeriodicOrbit G) ∧
      ∃ φ:ℕ→ℕ,StrictMono φ ∧ Tendsto (fun n=>(w.nests (φ n)).l) atTop (𝓝 0) ∧
        Tendsto (fun n=>(w.nests (φ n)).c) atTop (𝓝 0):=by
  obtain ⟨w,hz⟩:=minimum_trace hp ht h
  have hq:w.chart.q<0:=w.equal.1.symm ▸ hp.right
  have hs:MapClusterPt 0 atTop (fun n=>(w.nests n).c):=
    ((w.to_zero hq).mapClusterPt).mono tail_le
  obtain ⟨φ,hφ,he⟩:=hs.tendsto_subseq
  exact ⟨w,hz,(w.lower_order hq).1,(w.lower_order hq).2,w.no_orbit hq,φ,hφ,
    squeeze_zero (fun n => (w.nests (φ n)).low.ray.pos.le) (fun n => (w.nests (φ n)).lc.le) he,he⟩
end Chambers.Jetty