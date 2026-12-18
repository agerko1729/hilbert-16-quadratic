import AscendBasinGuard261
import AscendBasinNode261

/-! Complete local regularity from strict displacement tests
in the two non-positive-degree charts. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles
open Bautin (model)
variable {p : Params} {m : Plane} {L I J R : ℝ}

theorem Area.interior (h : Area p) (hc : 0≤p.C) (N : Network (model p)) : N.Interior := by
  apply N.interior h.infinity
  rw [ne_eq,positive_definite,model_field]
  exact fun he => (model_positive he).2.not_ge hc

theorem Area.anchor (h : Area p) (hc : 0≤p.C) (hs : SimpleZeros (model p))
    (he : p.field.eval m=0) (hd : 0<p.field.det m) (hy : 0<m.2) (hn : circuit (model p)) :
    m∈p.field.good ∧ ∃ K, Wheel.Anchored (model p) m K ∧ Wheel.Separate (model p) K := by
  obtain ⟨N⟩ := network_of_circuit hn
  have hz : vel (model p) m=0 := (evalu ..).symm.trans he
  have hdet : 0<det (model p) m := by rw [←field_det,model_field];exact hd
  obtain ⟨u,K,h₀,hf,hk,hj⟩ := Wheel.anchored_network (h.interior hc N) hs h.infinity hz hdet
  rw [←evalu] at h₀
  rw [Node.Focus,Affine.trace_jac,Affine.determinant_jac,←field_trace,←field_det,model_field] at hf
  have hg : u∈p.field.good := ⟨h₀,hf⟩
  rcases (axis_zero h h₀).1.lt_or_gt with hu|hu
  · exact ((h.node hc h₀ hu).not_ge hf.le).elim
  have hv := h.same h₀ he hu hy (good_det hg).le hd.le
  exact hv ▸ ⟨hg,K,hk,hj⟩

theorem Waves.firm (w : Waves p m L I J R) (h : Index p) (ha : 0<p.A) (hb : 0≤p.β)
    (hc : 0≤p.C) (hs : SimpleZeros (model p)) : Win p := by
  apply w.win h ha hb
  obtain ⟨s,_⟩ := w.roots
  have hp := h.sink ha hb s w.sink
  have hu := area hp s
  refine ⟨hs,fun hn => ?_⟩
  obtain ⟨_,K,hk,hj⟩ := hu.anchor hc hs w.zero (good_det s.good) w.pos hn
  exact w.guard hp.mode hu.infinity hs K hk hj

theorem Waves.negative (w : Waves p m L I J R) (h : Index p) (ha : 0<p.A) (hq : p.q<0) : Win p := by
  obtain ⟨s,_⟩ := w.roots
  have hu := Basin.negative (s.least_bounds ⟨ha,h.low,hq,h.theta⟩)
  exact w.firm h ha (hu.theta.trans hu.back).le (hu.negative_C hq).le
    (hu.negative_simple hq w.zero w.pos (good_det s.good))

end Chambers.Ascend.Basin
