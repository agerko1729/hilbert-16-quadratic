import SecBridge261
import SecRise261

/-! Sufficient condition for a two-cycle interval.
Once the last return occurs with positive saddle trace,
compactness of nonexpanding cycles precludes forward
ordering of every pair of crossings. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.SecPair.Route
open Wheel
variable {L : Route} {E : ℝ}

def seen (L : Route) : Set ℝ := {t | ∃ x K, L.Crossing t x K}

theorem projection (ht : E∈L.interval) (hs : 0<tr (L.F E) (peg 1))
    (he : E∈closure L.seen) (hu : ∀ t∈L.seen, t≤E) : L.Works := by
  by_contra hn
  let C : Set ℝ := {x | ∃ K, L.Crossing E x K}
  have hsub : C⊆Icc 0 1 := by rintro x ⟨K,h⟩;exact ⟨h.positive.le,h.below.le⟩
  have ha (x) (hx : 0≤x) (hm : x∉C) :
      ∀ᶠ w : ℝ × ℝ in 𝓝 (E,x), ¬∃ K, L.Crossing w.1 w.2 K := by
    by_contra! hh
    exact hm (recover ht hx (expanding ht hs) (hh.mono (by
      rintro w ⟨K,h⟩;exact (h.extend hn).2)))
  have hnon : C.Nonempty := by
    by_contra! ha'
    have hi : ∀ᶠ t in 𝓝 E, ∀ x∈Icc (0:ℝ) 1, ¬∃ K, L.Crossing t x K := by
      apply isCompact_Icc.eventually_forall_of_forall_eventually
      exact fun x hx => ha x hx.1 (by simp [ha'])
    obtain ⟨t,⟨x,K,h⟩,hi⟩ := ((mem_closure_iff_frequently.mp he).and_eventually hi).exists
    exact hi x ⟨h.positive.le,h.below.le⟩ ⟨K,h⟩
  have hc : IsClosed C := by
    apply isClosed_of_closure_subset
    intro x hx
    have hp := closure_minimal hsub isClosed_Icc hx
    by_contra hn
    have hw : Tendsto (fun y : ℝ => (E,y)) (𝓝 x) (𝓝 (E,x)) := tendsto_const_nhds.prodMk_nhds tendsto_id
    exact mem_closure_iff_frequently.mp hx (hw.eventually (ha x hp.1 hn))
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

end Chambers.SecPair.Route
