import SpokeBridge261

/-! Sufficient condition for a two-cycle interval.
Once the last return occurs with positive saddle trace,
compactness of nonexpanding cycles precludes forward
ordering of every pair of crossings. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Spoke.Route
open Wheel
variable {L : Route} {E : ℝ}

def seen (L : Route) : Set ℝ := {t | ∃ x K, L.Crossing t x K}

def Fits (L : Route) (S : Set Space) (t : ℝ) :=
  ∀ x K, L.Crossing t x K → Lift.up '' K ⊆ S

theorem local_bound {S : Set Space} (hs : SimpleZeros (L.F E))
    (hi : ¬badInfinity (L.F E)) (hc : IsClosed S) (hp : Limit.Localized.Expands (L.F E) S)
    (hf : ∀ᶠ t in 𝓝 E,L.Fits S t) (hn : ¬ L.Works) :
    ∃R:ℝ,∀ᶠ t in 𝓝 E,∀x K,L.Crossing t x K → x≤R := by
  obtain ⟨R,hR⟩ := Limit.Localized.bounded hs hi hp hc
  refine ⟨R,?_⟩
  filter_upwards [hf,(L.cont.tendsto E).eventually hR] with t hfit hb x K hk
  have hv := hb _ (Lift.up_disk (peg x)) ((hk.extend hn).2 S (hfit _ _ hk))
  rwa [Lift.affine_up] at hv

theorem pointed_frequently {S : Set Space} {x : ℝ}
    (hf : ∀ᶠ t in 𝓝 E,L.Fits S t) (hn : ¬ L.Works)
    (hh : ∃ᶠ w : ℝ × ℝ in 𝓝 (E,x),∃ K,L.Crossing w.1 w.2 K) :
    ∃ᶠ w : ℝ × ℝ in 𝓝 (E,x),Limit.Localized.pointed S (L.F w.1) (Lift.up (peg w.2)) := by
  apply (hh.and_eventually ((continuous_fst.tendsto (E,x)).eventually hf)).mono
  rintro w ⟨⟨K,h⟩,hw⟩
  exact (h.extend hn).2 S (hw _ _ h)

theorem at_boundary {S : Set Space} (hs : SimpleZeros (L.F E))
    (hi : ¬badInfinity (L.F E)) (hc : IsClosed S) (hp : Limit.Localized.Expands (L.F E) S)
    (hf : ∀ᶠ t in 𝓝 E,L.Fits S t) (hn : ¬ L.Works) (he : E∈closure L.seen) :
    ∃x:ℝ,0≤x ∧ ∃ᶠ w : ℝ × ℝ in 𝓝 (E,x),Limit.Localized.pointed S (L.F w.1) (Lift.up (peg w.2)) := by
  obtain ⟨R,hR⟩ := local_bound hs hi hc hp hf hn
  by_contra! ha
  have hu : ∀ᶠ t in 𝓝 E, ∀x∈Icc (0:ℝ) R, ¬∃K,L.Crossing t x K := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro x hx
    by_contra! hh
    exact pointed_frequently hf hn hh (ha x hx.1)
  obtain ⟨t,⟨x,K,h⟩,hu,hR⟩ := ((mem_closure_iff_frequently.mp he).and_eventually (hu.and hR)).exists
  exact hu x ⟨h.positive.le,hR _ _ h⟩ ⟨K,h⟩

theorem projection {S : Set Space} (ht : E∈L.interval)
    (hc : IsClosed S) (hp : Limit.Localized.Expands (L.F E) S) (hf : ∀ᶠ t in 𝓝 E,L.Fits S t)
    (he : E∈closure L.seen) (hu : ∀ t∈L.seen, t≤E) : L.Works := by
  by_contra hn
  let C : Set ℝ := {x | ∃ K, L.Crossing E x K}
  obtain ⟨R,hR⟩ := local_bound (L.simple _ ht) (L.good _ ht) hc hp hf hn
  have hsub : C⊆Icc 0 R := by rintro x ⟨K,h⟩;exact ⟨h.positive.le,(mem_of_mem_nhds hR) x K h⟩
  have ha (x) (hx : 0≤x) (hm : x∉C) :
      ∀ᶠ w : ℝ × ℝ in 𝓝 (E,x), ¬∃ K, L.Crossing w.1 w.2 K := by
    by_contra! hh
    exact hm (recover hc ht hx hp (pointed_frequently hf hn hh))
  obtain ⟨y,hy,hy'⟩ := at_boundary (L.simple _ ht) (L.good _ ht) hc hp hf hn he
  have hnon : C.Nonempty := ⟨y,recover hc ht hy hp hy'⟩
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

end Chambers.Spoke.Route
