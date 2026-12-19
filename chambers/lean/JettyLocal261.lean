import JettyInward261
import JettySheet261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Jetty
open FourCycles Saddle Restoration Confinement One.Stable
open Ascend Ascend.Basin
open Bautin (model)
variable {p:Params} {m:Plane} {x y L I J:ℝ}
open Sct.Jump (Site F decode)
open Sct.Jump.Fade (axis paint ink tower)
open ChamberWeakWall (Wall)
variable {v:Site} {z:Space}
namespace Dock
open Vale (Pin)
open Vale.Germ (tuned)
open Sct.Jump.Fade (cap canvas)
variable (h:Dock p) {a:Site→Plane} (ha:Pin p (Ascend.vertex p) a)
  {H:Signed (field (model p)) (Ascend.vertex p)}
open Sct.Jump.Fade.Patch (Key floor rod bias gain Quarter Border)
variable {f:Coeff}
namespace Solve
variable (s:Solve a H)
include h ha
theorem ready:∀ᶠ w in 𝓝 (point p),ContinuousAt s.view w ∧ ContinuousAt (Sct.Jump.F ∘ s.map) w ∧
    (w∈Quarter → Shoots (s.view w) ∧ LeastSide (decode (s.map w)) ∧ ∃ L J,Curl (decode (s.map w)) (a (s.map w)) L (rod w) J):=by
  obtain ⟨J,_,hh⟩:=Vale.second_range h.mark h.first h.strength zero_lt_one
  have hz:AnalyticAt ℝ Sct.Jump.F (code p):=Sct.Jump.Wire.Flex.Freg h.mark.bank
  filter_upwards [(s.reg_map h).eventually (by simp),(s.upto h).eventually ha.smooth.eventually_analyticAt,
    (s.upto h).eventually hz.eventually_analyticAt,s.shooting h ha,(s.peek h ha).eventually (h.curls ha hh.2.1)]
    with w hm he hf hs ht
  refine ⟨(show ContinuousAt rod w by unfold rod;fun_prop).prodMk
    (hm.continuousAt.prodMk (he.continuousAt.comp hm.continuousAt)),hf.continuousAt.comp hm.continuousAt,?_⟩
  intro hw;obtain ⟨_,hu,L,hL⟩:=ht (hs hw)
  exact ⟨hs hw,hu,L,J,hL⟩
theorem sector (hf:Label f p) (hk:¬circuit (model p)):
    ∀ᶠ w in 𝓝 (point p),ContinuousAt s.view w ∧ (w∈Quarter → s.view w∈Visit f):=by
  obtain ⟨r,hr,hu⟩:=Metric.mem_nhds_iff.mp ((s.ready h ha).and ((s.upto h).eventually (h.open_no_loop hk)))
  let K:=Metric.ball (point p) r ∩ Quarter
  have hr':Metric.ball (point p) r∈𝓝 (point p):=Metric.ball_mem_nhds _ hr
  obtain ⟨u,hu',hv⟩:=((s.frequent h ha hf).and_eventually hr').exists
  have hu₀:u∈K:=⟨hv,hu'.1⟩
  have hh:ContinuousOn (Sct.Jump.F ∘ s.map) K:=fun w hw=>(hu hw.1).1.2.1.continuousWithinAt
  have hp:=(((convex_ball _ _).inter Sct.Jump.Fade.Patch.convex).isPathConnected ⟨u,hu₀⟩).image' hh
  have ht:(Sct.Jump.F ∘ s.map) '' K⊆U:=by
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨_,hk,L,J,he⟩:=(hu hw.1).1.2.2 hw.2
    exact he.regular hk (hu hw.1).2
  filter_upwards [hr'] with w hw
  refine ⟨(hu hw).1.1,fun hv=>⟨((hu hw).1.2.2 hv).1,hu'.2.trans ?_⟩⟩
  exact (hp.joinedIn _ (mem_image_of_mem _ hu₀) _ (mem_image_of_mem _ ⟨hw,hv⟩)).mono ht
end Solve
theorem nearby (h:Dock p) (hf:Label f p) (hk:¬circuit (model p)):
    ∀ᶠ v in 𝓝 (code p),Dock (decode v) → Label f (decode v):=by
  obtain ⟨a,ha⟩:=Vale.pin h.mark
  obtain ⟨H⟩:=(Vale.point_trace h.mark).sectionFlow
  obtain ⟨s⟩:=h.solve ha H
  have hv:=s.sector h ha hf hk
  have hu:=Solve.point_cont.tendsto (code p)
  filter_upwards [s.sheet h ha,hu.eventually (eventually_eventually_nhds.mpr hv)] with v he ht hp
  have hw:=ht.self_of_nhds.1.tendsto
  rw [he hp] at hw
  refine ⟨hf.1,mem_closure_iff_frequently.mpr (hw.frequently ?_)⟩
  exact ((Sct.Jump.Fade.Patch.from_floor (axis v)).and_eventually ht).mono fun _ hu=>hu.2.2 hu.1
theorem unique (h:Dock p) (hf:Label f p) {g:Coeff} (hg:Label g p) (hk:¬circuit (model p)):JoinedIn U f g:=by
  obtain ⟨a,ha⟩:=Vale.pin h.mark
  obtain ⟨H⟩:=(Vale.point_trace h.mark).sectionFlow
  obtain ⟨s⟩:=h.solve ha H
  obtain ⟨w,hw,hh⟩:=((s.frequent h ha hg).and_eventually (s.sector h ha hf hk)).exists
  exact (hh.2 hw.1).2.trans hw.2.symm
end Dock
end Chambers.Jetty