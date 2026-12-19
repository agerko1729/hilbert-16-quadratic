import JettyChallenge261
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
theorem loop (hq:w.chart.q<0) (ht:w.chart.field.trace w.src<0):circuit (model w.chart):=by
  by_contra! hn
  obtain ⟨J,hj,hJ⟩:=w.fence ht
  obtain ⟨a,ha⟩:=w.graph
  obtain ⟨d,hd,hu⟩:=w.downhill hq ht ha
  have hv:=away w.range w.focus w.upper hq hJ ha hn (fun x hx h=>hj.not_ge ((w.only hq ht h) ▸ hx))
  have hf:Continuous (straight d):=by unfold straight;fun_prop
  have hf':Tendsto (straight d) (𝓝 (code w.chart,(0:ℝ))) (𝓝 (code w.chart)):=by
    simpa [straight] using hf.tendsto (code w.chart,0)
  apply w.challenge hq ht ha hj hJ hu hd
  obtain ⟨T,hT,hv⟩:=Motion.duration (hf'.eventually hv)
  exact ⟨T,hT,(w.here.eventually hv).mono fun _ h _ ht=>h _ (Ioc_subset_Icc_self ht)⟩
theorem exclusive (hq:w.chart.q<0) (ht:w.chart.field.trace w.src<0):
    ∃! G,w.chart.field.PeriodicOrbit G:=by
  have h:=w.strong ht
  refine ⟨_,h.periodic,?_⟩
  intro G hG
  have hs:Surrounds G w.src:=(Corners.scope hq (w.range.negative_C hq) w.focus).surround hG
  obtain ⟨u,_,hu,he⟩:=launches hG hs
  have hr:=disk_return hG hs w.zero (horiz _) hu (he true) _ ⟨hu,le_rfl⟩
  have hv:=periodic_fixed hG hs w.zero (horiz _) hu (he true)
  have hx:=w.only hq ht ⟨w.zero,w.upper,hr,hv⟩
  exact hG.eq_of_mem h.periodic (hx ▸ he true) h.launch_mem
theorem contacts (hq:w.chart.q<0) (ht:w.chart.field.trace w.src<0):
    (∃! G,w.chart.field.PeriodicOrbit G) ∧ neutral (model w.chart) ∧
    circuit (model w.chart) ∧ 0<Trident.G w.chart:=by
  have hc:=w.loop hq ht
  have hg:=w.toCargo.nonnegative hq
  exact ⟨w.exclusive hq ht,w.event hq ht,hc,
    hg.lt_of_ne (fun he=>(w.toCargo.sound hq).edgeCase he.symm ht.le hc)⟩
end Arrival
theorem minimum_alternative (hp:LeastSide p) (ht:p.field.trace m<0) (h:Corners.Loaded 2 (model p) m):
    ∃ w:Arrival p,w.chart.field.trace w.src=0 ∨
      (w.chart.field.trace w.src<0 ∧ (∃! G,w.chart.field.PeriodicOrbit G) ∧
        neutral (model w.chart) ∧ circuit (model w.chart) ∧ 0<Trident.G w.chart):=by
  obtain ⟨v⟩:=pair h ht
  obtain ⟨w⟩:=arrival hp v
  rcases w.tr_le.eq_or_lt with he|he
  · exact ⟨w,.inl he⟩
  exact ⟨w,.inr ⟨he,w.contacts (w.equal.1.symm ▸ hp.right) he⟩⟩
end Chambers.Jetty