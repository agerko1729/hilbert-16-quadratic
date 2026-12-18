import CrowdGeneric261
import CrowdStrongLine261

/-! Paths stop at the first encounter with the invariant axis or
approach a crowded weak station with nonhorizontal saddle. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
open Node.Elliptic (F M reachTime code finite_turn code_same same_left)
variable {f : Coeff} {a b t : ℝ} {s : Plane}

theorem Expedition.prime (h : Expedition a b f s) :
    ∃ g v, Expedition a b g v ∧ JoinedIn U f g ∧ code a g≠0 ∧ RegularTurn a b g v := by
  obtain ⟨k,_,hk,hj,hv⟩ := h.starting
  obtain ⟨g,v,hg,hs,hgj,hu⟩ := hk.avoid (finite_turn hv b)
  refine ⟨g,v,hg,hj.trans hgj,(code_same hs).trans_ne hv,?_⟩
  intro t ht hy
  by_cases hn : code a (F a b g t)=0
  swap;exact .inr hn
  have he : code a (F a b k t)=0 := (code_same (same_left hs (M a b t))).symm.trans hn
  have hv : 0 ≤ tr (F a b g t) 0 := by
    rw [hg.toVenture.value];exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ht.2) hg.toVenture.falls.le
  rcases hu _ he ht.1 with ha|⟨z,hz,hd,hk⟩
  · exact .inl (ha.resolve_left hv.not_gt)
  rw [hg.toVenture.solo _ _ hz hd] at hk
  exact (hy.not_gt hk).elim


theorem Venture.initial (h : Venture a b f s) : Shoots f a b s := by
  simpa [Node.Elliptic.start] using h.shoots (left_mem_Icc.mpr h.duration.le)

theorem Expedition.outside (h : Expedition a b f s) (he : equalCounts (sizes f 0))
    (hv : code a f≠0) (hy : depth a f s≤0) : Landed f := by
  let k := h.toVenture.initial
  rcases hy.eq_or_lt with hy|hy
  · exact k.landed hy h.source
  have hu := h.toVenture.toTurnBase
  have hg := hu.model.forward (Wheel.simple_push hu.push k.simple) (k.full.push hu.push)
    (hu.nonflat hv) k.here k.high (h.source.trans_eq k.value.symm) k.moves k.index hy
  exact h.lands he ⟨hy,k.high,hg⟩

theorem Venture.hit (h : Venture a b f s) (hv : 0<depth a f s)
    (ht : 0≤t) (he : depthAt a b f s t≤0) :
    ∃u∈Icc 0 t,depthAt a b f s u=0 ∧ ∀v∈Icc 0 u,0≤depthAt a b f s v := by
  let R := depthAt a b f s
  have ha : 0<R 0 := by simpa [R,depthAt,Node.Elliptic.start] using hv
  let S := Icc 0 t ∩ {u|R u≤0}
  have hs : IsCompact S := isCompact_Icc.inter_right (isClosed_le h.reaches continuous_const)
  obtain ⟨u,hu,hh⟩ := hs.exists_isMinOn (show S.Nonempty from ⟨t,⟨ht,le_rfl⟩,he⟩) continuousOn_id
  have hp : 0<u := hu.1.1.lt_of_ne fun he=>ha.not_ge (he ▸ hu.2)
  have hk : ∀v∈Ico 0 u,0≤R v := by
    intro v hv
    by_contra! hw
    exact hv.2.not_ge (hh ⟨⟨hv.1,hv.2.le.trans hu.1.2⟩,hw.le⟩)
  have hl : 0≤R u := by
    refine ge_of_tendsto ((h.reaches.tendsto u).mono_left (nhdsWithin_le_nhds (s:=Iio u))) ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hp),self_mem_nhdsWithin] with v hv hw
    exact hk v ⟨hv.le,hw⟩
  refine ⟨u,hu.1,le_antisymm hu.2 hl,?_⟩
  intro v hv
  rcases hv.2.eq_or_lt with rfl|hw
  · exact hl
  exact hk v ⟨hv.1,hw⟩

def Uncut (a b : ℝ) (f : Coeff) (s : Plane) :=
  ∀t∈Ico 0 (reachTime a b f),0<depthAt a b f s t

theorem Expedition.march (h : Expedition a b f s) (he : equalCounts (sizes f 0)) :
    Landed f ∨ ∃g v, Expedition a b g v ∧ JoinedIn U f g ∧ RegularTurn a b g v ∧ Uncut a b g v := by
  obtain ⟨g,v,hg,hj,ha,hk⟩ := h.prime
  have htot : (sizes g 0).1=(sizes f 0).1 := by
    have hn := mk_eq_of_joined hj.symm.joined_subtype
    have hk := Capture.count_constant.apply_eq_of_isPreconnected isPreconnected_connectedComponent
      (ConnectedComponents.coe_eq_coe'.mp hn) mem_connectedComponent
    simpa only [sphere_count_eq (nonneutral hg.regular),sphere_count_eq (nonneutral h.regular),sizes] using hk
  have he' : equalCounts (sizes g 0) := htot.trans (he.trans (h.one.trans hg.one.symm))
  by_cases hv : 0<depth a g v
  swap;exact .inl ((hg.outside he' ha (le_of_not_gt hv)).prepend hj)
  by_cases hu : Uncut a b g v
  · exact .inr ⟨_,_,hg,hj,hk,hu⟩
  unfold Uncut at hu
  push Not at hu
  obtain ⟨t,ht,hu⟩ := hu
  let k := hg.toVenture
  obtain ⟨u,hu,hy,hh⟩ := k.hit hv ht.1 hu
  have hv' := hu.2.trans_lt ht.2
  exact .inl (((k.shoots ⟨hu.1,hv'.le⟩).landed hy (k.lower hv')).prepend (hj.trans (k.walk hk ⟨hu.1,hv'⟩ hh)))
end Chambers.Fence.Crowd
