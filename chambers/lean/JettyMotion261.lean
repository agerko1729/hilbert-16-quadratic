import JettyObstruct261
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
theorem mission (hq:w.chart.q<0) (ha:Pin w.chart w.src a) (k:Curl w.chart w.src L I J):
    ∀ᶠ u in 𝓝 (code w.chart,(0:ℝ)),0<u.2 → Seal a J u.1 → Trip a (route u.1 u.2):=by
  have hc:=w.range.negative_C hq
  obtain ⟨s,hs⟩:=Crest.tip w.range hc
  obtain ⟨V⟩:=Crest.Below.twin w.range hq hs w.focus w.upper w.tr_le (i:=1) zero_le_one
  have hb:=deny (V.up.moves ha w.range hc hs w.focus w.upper k.core w.tr_le (fun _=>w.toCargo.nonnegative hq))
  have ht:Tendsto transfer (𝓝 (code w.chart,(0:ℝ))) (𝓝 (first w.chart (Vale.raise 1))):=by
    simpa only [transfer_start] using transfer_cont.tendsto (code w.chart,(0:ℝ))
  have hv:Tendsto (fun u:Patch×ℝ=>route u.1 u.2) (𝓝 (code w.chart,(0:ℝ))) (𝓝 (code w.chart)):=ht.fst_nhds.fst_nhds
  filter_upwards [ht.eventually hb,hv.eventually (pending k w.range hq ha),
    hv.eventually (Trident.vicinity w.range hq)] with u hu hh hl hr hs
  rw [transfer_end u] at hu
  exact ⟨hl.1,hh (hu hr hs)⟩
theorem no_curl (hq:w.chart.q<0) (hj:w.c<J) (k:Curl w.chart w.src L I J):False:=by
  obtain ⟨a,ha⟩:=w.graph
  obtain ⟨T,hT,h⟩:=Motion.duration (w.mission hq ha k)
  apply w.obstruction (a:=a) hT
  filter_upwards [w.here.eventually h,w.pointed ha,w.radius.eventually (Iio_mem_nhds hj),
    w.here.eventually (grows k w.range.toIndex ha),w.here.eventually (Trident.vicinity w.range hq)]
    with n hh he hl hu hv t ht
  rcases ht.1.eq_or_lt with rfl|ht'
  · rw [route_start,Trip,form_code,he]
    exact ⟨hv.1,⟨w.nests n⟩⟩
  apply hh t ht ht'
  rw [Seal,form_code,he]
  rw [form_code,he] at hu
  exact ⟨hu.sink,hu.core,(w.nests n).sealed hl hu.core⟩
end Arrival
end Chambers.Jetty