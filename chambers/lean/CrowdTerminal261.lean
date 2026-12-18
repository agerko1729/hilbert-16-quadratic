import CrowdIntersections261
/-! Terminal crossing argument in the expanding sector.
The persistent cut excludes all polar endpoints. This
extends SecProject261 to extra positive equilibria. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.CrowdPair.Route
open Wheel
variable {L : Route} {t x : ℝ}

theorem expanding (ht : t∈L.interval) (hs : 0<tr (L.F t) (peg 1)) : Limit.WithCut.Expands (L.F t) := by
  refine ⟨L.one _ ht,Fence.Crowd.cut_near (L.good _ ht) (L.one _ ht) (L.saddle _ ht) (L.index _ ht),?_⟩
  intro z hz hw
  have he := finite_zero hw.ne' hz.2.1
  have hd := (hz.2.2.resolve_right (fun hh=>hw.ne' hh.1)).2
  have hh : 0<tr (L.F t) (affine z) := by rwa [L.solo _ ht _ he.2 hd]
  have hv : radial (L.F t) z=0 := by
    have hx := congrArg Prod.snd hz.2.1
    exact neg_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hw.ne')
  rw [Return.divS_affine _ hw.ne',hv,mul_zero,sub_zero]
  exact mul_pos hw hh


theorem notweak (ht : t∈L.interval) (hx : x∈Icc (0:ℝ) 1) : ¬Limit.weak (L.F t) (Lift.up (peg x)) := by
  intro he
  have hh := (finite_zero he.2.1.ne' he.1.2).2
  have hd := he.2.2
  rw [Lift.affine_up] at hh hd
  rcases hx.1.eq_or_lt with ha|ha
  · subst x;exact (L.trace _ ht).ne' hd.2
  rcases hx.2.eq_or_lt with hb|hb
  · subst x;exact (L.index _ ht).not_gt hd.1
  exact spin_move (L.speed ht ⟨ha,hb⟩) hh

theorem recover (ht : t∈L.interval) (hx : x∈Icc (0:ℝ) 1) (hs : Limit.WithCut.Expands (L.F t))
    (he : ∃ᶠ w : ℝ × ℝ in 𝓝 (t,x), Limit.pointed (L.F w.1) (Lift.up (peg w.2))) :
    ∃ K, L.Crossing t x K := by
  let pair := fun w : ℝ × ℝ => (L.F w.1,Lift.up (peg w.2))
  have hc : Continuous pair := (L.cont.comp continuous_fst).prodMk
    (Lift.continuous_up.comp (continuous_snd.prodMk continuous_const))
  obtain ⟨z,T,hz,hp⟩ := Limit.WithCut.pointed_limit (L.simple _ ht) (L.good _ ht) hs (notweak ht hx)
    ((hc.tendsto (t,x)).frequently he)
  have hm : peg x∈range (affine ∘ z) := ⟨0,by rw [comp_apply,hp,Lift.affine_up]⟩
  have hn : vel (L.F t) (peg x)≠0 := by simpa [hp,Lift.affine_up] using hz.toTrajectory.affine_moving (hz.interior 0).ne'
  have ha := hx.1.lt_of_ne (fun he=>hn (he ▸ (L.rotor _ ht).base))
  have hb := hx.2.lt_of_ne (fun he=>hn (he.symm ▸ L.saddle _ ht))
  have hu := peg_marks (L.rotor _ ht) (L.focus _ ht) (L.saddle _ ht) (L.index _ ht) ⟨ha,hb⟩ hz.projects hm
  exact ⟨_,ht,ha,hz.projects,hu,(L.guard ht hz.projects hu).orbit_rim hz.projects hm⟩

variable {L : Route} {E : ℝ}

def seen (L : Route) : Set ℝ := {t | ∃ x K, L.Crossing t x K}

theorem projection (ht : E∈L.interval) (hs : 0<tr (L.F E) (peg 1))
    (he : E∈closure L.seen) (hu : ∀ t∈L.seen, t≤E) : L.Works := by
  by_contra hn
  let C : Set ℝ := {x | ∃ K, L.Crossing E x K}
  have hsub : C⊆Icc 0 1 := by rintro x ⟨K,h⟩;exact ⟨h.positive.le,h.below.le⟩
  have ha (x) (hx : x∈Icc (0:ℝ) 1) (hm : x∉C) :
      ∀ᶠ w : ℝ × ℝ in 𝓝 (E,x), ¬∃ K, L.Crossing w.1 w.2 K := by
    by_contra! hh
    exact hm (recover ht hx (expanding ht hs) (hh.mono (by
      rintro w ⟨K,h⟩;exact (h.extend hn).2)))
  have hnon : C.Nonempty := by
    by_contra! ha'
    have hi : ∀ᶠ t in 𝓝 E, ∀ x∈Icc (0:ℝ) 1, ¬∃ K, L.Crossing t x K := by
      apply isCompact_Icc.eventually_forall_of_forall_eventually
      exact fun x hx => ha x hx (by simp [ha'])
    obtain ⟨t,⟨x,K,h⟩,hi⟩ := ((mem_closure_iff_frequently.mp he).and_eventually hi).exists
    exact hi x ⟨h.positive.le,h.below.le⟩ ⟨K,h⟩
  have hc : IsClosed C := by
    apply isClosed_of_closure_subset
    intro x hx
    have hp := closure_minimal hsub isClosed_Icc hx
    by_contra hn
    have hw : Tendsto (fun y : ℝ => (E,y)) (𝓝 x) (𝓝 (E,x)) := tendsto_const_nhds.prodMk_nhds tendsto_id
    exact mem_closure_iff_frequently.mp hx (hw.eventually (ha x hp hn))
  obtain ⟨x,⟨K,h⟩,hmax⟩ := (isCompact_Icc.of_isClosed_subset hc hsub).exists_isGreatest hnon
  obtain ⟨v,y,G,k,hv,hxy⟩ := (h.extend hn).1
  have he : v=E := (hu v ⟨y,G,k⟩).antisymm hv
  subst v
  exact hxy.not_ge (hmax ⟨G,k⟩)

theorem sufficient (hk : L.seen.Nonempty)
    (hs : ∀ t∈closure L.seen, 0<t → t<L.top ∧ 0<tr (L.F t) (peg 1)) : L.Works := by
  have hsub : L.seen⊆Icc 0 L.top := by
    rintro _ ⟨x,K,h⟩;exact ⟨h.ht.1.le,h.ht.2.le⟩
  have hc := isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal hsub isClosed_Icc)
  obtain ⟨E,hE,he⟩ := hc.exists_isGreatest (hk.mono subset_closure)
  obtain ⟨t,x,K,h⟩ := hk
  have hp := h.ht.1.trans_le (he (subset_closure (show t∈L.seen from ⟨x,K,h⟩)))
  exact projection ⟨hp,(hs _ hE hp).1⟩ (hs _ hE hp).2 hE (fun _ h => he (subset_closure h))

end Chambers.CrowdPair.Route

