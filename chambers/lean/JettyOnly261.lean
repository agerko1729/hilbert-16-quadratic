import JettyRise261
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
theorem not_ordered (hq:w.chart.q<0) (ht:w.chart.field.trace w.src<0)
    (h:Cross w.chart w.src x) (k:Cross w.chart w.src y) (hx:x<y):False:=by
  obtain ⟨L,J,hL,hl,hj,h₁,h₂,hh⟩:=sink_window k ht h.ray.pos hx.le
  obtain ⟨u,hu,hn⟩:=w.between hq ht h k hx (fun _ ht=>hh _ ⟨ht.1,ht.2.trans hj.le⟩)
  have hJ:=lt_of_le_of_ne (w.nonpos hq ht (k.ray.pos.trans hj) hh) h₂
  obtain ⟨a,ha⟩:=w.graph
  have h₃:=w.hold ht ha (hl.trans hu.1).le h₁ hn
    (fun _ ht=>hh _ ⟨hL.trans_le ht.1,ht.2.trans (hu.2.trans hj).le⟩)
  have h₄:=w.hold ht ha (hu.2.trans hj).le hn hJ
    (fun _ ht=>hh _ ⟨(h.ray.pos.trans hu.1).trans_le ht.1,ht.2⟩)
  let V (t:ℝ):=straight (raise 1) (code w.chart,t)
  have hv:Continuous V:=by unfold V straight;fun_prop
  have hv':Tendsto V (𝓝[>] 0) (𝓝 (code w.chart)):=by
    simpa [V,straight] using (hv.tendsto 0).mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  obtain ⟨t,⟨h₃,h₄⟩,h₅,h₆⟩:=((hv'.eventually (h₃.and h₄)).and ((w.primary hq ht ha h).and (w.primary hq ht ha k))).exists
  have H:=h₃ _ ⟨hl,hu.1⟩ h₅
  have M:=h₄ _ ⟨hu.2,hj⟩ h₆
  obtain ⟨a,ha,hA,_⟩:=H.first
  obtain ⟨b,hb,hB,_⟩:=H.second
  obtain ⟨c,hc,hC,_⟩:=M.first
  obtain ⟨d,hd,hD,_⟩:=M.second
  exact H.no_four hA hB hC hD (ha.2.trans hb.1) (hb.2.trans hc.1) (hc.2.trans hd.1)
theorem only (hq:w.chart.q<0) (ht:w.chart.field.trace w.src<0) (h:Cross w.chart w.src x):x=w.c:=by
  have hc:=w.strong ht
  rcases lt_trichotomy x w.c with hl|he|hr
  · exact (w.not_ordered hq ht h hc hl).elim
  · exact he
  exact (w.not_ordered hq ht hc h hr).elim
end Arrival
end Chambers.Jetty