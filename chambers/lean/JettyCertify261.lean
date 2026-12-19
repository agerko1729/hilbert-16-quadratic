import JettyExterior261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles Confinement One.Stable
variable {p:Params} {m:Plane} {L I J x y z t:ℝ}
namespace Curl
variable (w:Curl p m L I J) (hp:SinkMode p)
include w hp
open Bautin (model)
theorem hyper {G : Orbit} (hg : p.field.PeriodicOrbit G)
    (hs : Surrounds G m) : p.field.hyperbolic G := by
  obtain ⟨u,_,hu,he⟩ := launches hg hs
  have hr := disk_return hg hs w.zero (horiz p) hu (he true) _ ⟨hu,le_rfl⟩
  have hv := periodic_fixed hg hs w.zero (horiz p) hu (he true)
  have hh:Cross p m (u true):=⟨w.zero,w.pos,hr,hv⟩
  have hne : deriv (Confinement.delta p.field m) (u true)≠0 := w.nonflat hp hh
  rw [delta_eq hr w.zero,sub_ne_zero] at hne
  obtain ⟨Γ,hΓ,hP⟩ := hr.orbit w.zero hv
  have hmem : launch m (u true)∈Γ∩markRay m := hΓ.symm ▸ mem_singleton _
  rw [hg.eq_of_mem hP.periodic (he true) hmem.1]
  exact ⟨_,_,hP,hne⟩



omit hp

theorem regular (h:LeastSide p) (hk:¬circuit (model p)):model p∈U:=by
  have hh:=w.least h
  have hu:=Basin.negative hh
  have hc:=hu.negative_C h.right
  have ht:tr (model p) m<0:=by rw [←field_trace,model_field];exact w.sink
  have hz:=Corners.scope h.right hc w.good
  have hp:SinkMode p:=(show SinkSide p from .inl hh).mode
  have hn:¬neutral (model p):=by
    apply Capture.nonneutral_of_hyperbolic
    intro G hG
    have he:=hz.surround hG
    rw [model_field] at hG ⊢
    exact w.hyper hp hG he
  have he:model p∈U:=by
    apply (regular_iff _).mpr
    rintro (h|h|h|h)
    · exact hz.nobad ht.ne h
    · exact hz.inf h
    · exact hn h
    exact hk h
  exact he
theorem sized (h:LeastSide p) (hu:model p∈U) (hn:(field (model p)).cycles.encard=2):
    Corners.Loaded 2 (model p) m:=by
  have hh:=Corners.scope h.right ((Basin.negative (w.least h)).negative_C h.right) w.good
  have ht:tr (model p) m<0:=by rw [←field_trace,model_field];exact w.sink
  refine ⟨hu,hh.zero,w.pos,ht.ne,?_⟩
  rw [Affine.sizes,←hh.all,hn];rfl
end Curl
end Chambers.Ascend.Basin