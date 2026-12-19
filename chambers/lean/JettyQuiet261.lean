import JettyShield261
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
open Ascend (Base)
open Crest.Transfer (Input step first advance)
variable {z:Patch} {e:Base}
open FourCycles Confinement One.Stable
open Ascend (model_field)
theorem landed (hm:m∈p.field.good) (hy:0<m.2) (hq:p.q<0) (hc:0<p.C)
    (hj:∀ x≥J,¬Cross p m x) {T:ℝ} {z:ℝ→Space} (h:ClosedOrbit (model p) z T):
    ∃ t,z t∈land m J:=by
  have hv:=h.projects
  have hh:=(Corners.scope hq hc hm).surround hv
  rw [model_field] at hv
  obtain ⟨u,_,hu,he⟩:=launches hv hh
  have hr:=disk_return hv hh hm.1 (horiz p) hu (he true) _ ⟨hu,le_rfl⟩
  have hv':=periodic_fixed hv hh hm.1 (horiz p) hu (he true)
  have hl:u true<J:=lt_of_not_ge fun hx=>hj _ hx ⟨hm.1,hy,hr,hv'⟩
  obtain ⟨t,ht⟩:=he true
  exact ⟨t,_,⟨hu.le,hl.le⟩,by dsimp only;rw [←ht,Function.comp_apply,up_affine (h.mem t) (h.interior t)]⟩
theorem away (h:Area p) (hm:m∈p.field.good) (hy:0<m.2) (hq:p.q<0) (hj:Core p m J) (ha:Pin p m a)
    (hk:¬circuit (model p)) (hn:∀ x≥J,¬Cross p m x):∀ᶠ z in 𝓝 (code p),ClosedSide a z J:=by
  have hv:=Corners.scope hq (h.negative_C hq) hm
  obtain ⟨S,hs,hS,he⟩:=shield h.range hm hy ha hj
  have hf:∀ w T,ClosedOrbit (model p) w T → ∃ t,S∈𝓝 (w t):=by
    intro w T hg
    obtain ⟨t,ht⟩:=landed hm hy hq (h.negative_C hq) hn hg
    exact ⟨t,hs.mem_nhds (hS ht)⟩
  have hW:∀ w,Limit.weak (model p) w → S∈𝓝 w:=by
    intro w hw
    have he:=hv.unique (finite_zero hw.2.1.ne' hw.1.2).2 hw.2.2.1.le
    have hh:launch m 0=affine w:=by simp [launch,he]
    exact hs.mem_nhds (hS ⟨0,⟨le_rfl,hj.1.le⟩,by dsimp only;rw [hh,up_affine hw.1.1 hw.2.1]⟩)
  have hg:∀ᶠ v in 𝓝 (code p),∀ r≥J,¬Cross (form v) (a v) r:=by
    have hw:=Limit.simple_capture (W:=fun _=>S) hv.simple hv.inf hk hf hW
    filter_upwards [he,(Ascend.Basin.model_cont (v:=code p) h.toIndex).eventually hw] with v he hw r hr H
    obtain ⟨z,T,hz,hG⟩:=Lift.of_periodic (show (field (model (form v))).PeriodicOrbit (Set.range H.L.z) from H.periodic)
    have hhit:∃t,z t∈S:=by
      rcases hw z T hz with h|⟨_,_,h⟩
      · exact h
      exact ⟨0,h (mem_range_self _)⟩
    obtain ⟨t,ht⟩:=hhit
    obtain ⟨x,hx,he'⟩:=hG ▸ mem_range_self t
    apply he _ ht r hr H
    simpa [←he'] using hx
  filter_upwards [eventually_eventually_nhds.mpr hg] with z hz
  exact (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hz
end Chambers.Jetty