import JettyLever261
import JettyDetect261
import JettyContacts261
import CrestPair261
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
open Sct.Jump.Wire.Flex (Panel)
open ChamberTimeIntegral (jDir)
def Favours (w:Arrival p) (a:Patch→Plane) (d:Base):=d.1<0 ∧ 0<Vale.lever w.chart a w.c d
theorem alpha_pos (ht:w.chart.field.trace w.src<0):0<w.chart.α:=by
  refine w.range.alpha.lt_of_ne ?_
  intro he
  have hi:=Crest.Below.meet w.range w.focus w.upper he.symm
  rw [(axis_zero w.range w.zero).2.2.2.2,hi.symm,Params.h,sub_self,zero_mul,zero_div] at ht
  exact lt_irrefl _ ht
theorem choices (hq:w.chart.q<0) (ht:w.chart.field.trace w.src<0) (ha:Pin w.chart w.src a):
    ∃ k:Sct.Jump.Knot (code w.chart),∃ P:Panel (code w.chart) k,
      (∃ d,w.Favours a d ∧ fderiv ℝ P.gap (code w.chart) (0,d)<0) ∧
      (∃ d,w.Favours a d ∧ 0<fderiv ℝ P.gap (code w.chart) (0,d)):=by
  obtain ⟨_,_,hn,hg⟩:=w.contacts hq ht
  obtain ⟨s,hs⟩:=Crest.tip w.range (w.range.negative_C hq)
  obtain ⟨z⟩:=bridge (w.toCargo.sound hq) hg hs hn
  have i:=w.strong ht
  obtain ⟨G,hG,hr⟩:=i.ray.orbit w.zero i.fix
  have hu:FourCycles.launch w.src w.c∈G∩markRay w.src:=hG.symm ▸ mem_singleton _
  have hh:G⊆upperHalfPlane:=by rw [hr.periodic.eq_of_mem i.periodic hu.1 i.launch_mem];exact i.upper
  have hd:=w.flat hq ht i
  rw [δ,delta_eq i.ray w.zero,sub_eq_zero] at hd
  obtain ⟨k,b,hk,_,_,hS,he,X,hX,ho,hi⟩:=ChamberNegativeAction.path w.range.pos (by linarith only [w.range.low])
    hq w.range.theta.le (w.alpha_pos ht) z hr hd hh
  obtain ⟨P⟩:=gauge w.range hs hk hS
  refine ⟨k,P,⟨Vale.force X,⟨hX,Vale.positive_at ha i b hu.1 hr hd hi⟩,(P.measure X).trans_lt ho⟩,?_⟩
  let D (t:ℝ):Base:=(t,jDir.e,jDir.j)
  have h₀:D 0=Vale.force jDir:=rfl
  have hl:0<Vale.lever w.chart a w.c (D 0):=by
    rw [h₀];exact Vale.positive_at ha i b hu.1 hr hd (div_pos he.2.1 b.d.bottom)
  have hu:0<fderiv ℝ P.gap (code w.chart) (0,D 0):=
    (div_pos he.2.2.1 (ChamberLoopGeometry.bottom k)).trans_eq (P.measure jDir).symm
  have hD:Continuous D:=by unfold D;fun_prop
  have hH:Continuous (fun t=>fderiv ℝ P.gap (code w.chart) (0,D t)):=by fun_prop
  have hh:∀ᶠ t in 𝓝 0,0<Vale.lever w.chart a w.c (D t) ∧ 0<fderiv ℝ P.gap (code w.chart) (0,D t):=
    (((Vale.lever_cont w.chart a w.c).comp hD).continuousAt.eventually_const_lt hl).and
      (hH.continuousAt.eventually_const_lt hu)
  obtain ⟨t,ht',hl,hu⟩:=(eventually_mem_nhdsWithin.and (hh.filter_mono
    (show 𝓝[<] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds))).exists
  exact ⟨D t,⟨ht',hl⟩,hu⟩
end Arrival
end Chambers.Jetty