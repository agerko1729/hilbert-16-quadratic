import Turns261

/-! Continuously many strict inequalities persist along an
interval when each first active constraint points inwards. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Beam
variable {X : Type} [TopologicalSpace X] {K : Set X} {V : ℝ × X → ℝ} {a b : ℝ}

theorem inward (hK : IsCompact K) (hc : Continuous V)
    (ha : ∀ s ∈ K, 0 < V (a,s))
    (hd : ∀ t, (∀ r ∈ K, 0 ≤ V (t,r)) → ∀ s ∈ K, V (t,s) = 0 →
      0 < deriv (fun u => V (u,s)) t)
    (hab : a ≤ b) : ∀ s ∈ K, 0 < V (b,s) := by
  intro s hs
  by_contra! hv
  let H := (Icc a b ×ˢ K) ∩ {q | V q ≤ 0}
  have hh : IsCompact H := (isCompact_Icc.prod hK).inter_right (isClosed_le hc continuous_const)
  have he : H.Nonempty := ⟨(b,s),⟨⟨hab,le_rfl⟩,hs⟩,hv⟩
  obtain ⟨⟨t,r⟩,⟨⟨⟨ht,ht'⟩,hr⟩,hz⟩,hm⟩ := hh.exists_isMinOn he continuous_fst.continuousOn
  have hlt : a < t := lt_of_le_of_ne ht fun e => (ha r hr).not_ge (e.symm ▸ hz)
  have hpos (k : X) (hk : k ∈ K) : ∀ᶠ u in 𝓝[<] t, 0 < V (u,k) := by
    filter_upwards [(eventually_gt_nhds hlt).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with u hu hu'
    change u < t at hu'
    by_contra! he
    exact hu'.not_ge (hm (show (u,k) ∈ H from ⟨⟨⟨hu.le,hu'.le.trans ht'⟩,hk⟩,he⟩))
  have hnon (k : X) (hk : k ∈ K) : 0 ≤ V (t,k) := by
    apply ge_of_tendsto (((hc.comp (continuous_id.prodMk continuous_const)).tendsto t).mono_left
      (show 𝓝[<] t ≤ 𝓝 t from nhdsWithin_le_nhds))
    exact (hpos k hk).mono fun u h => h.le
  have h₀ : V (t,r) = 0 := le_antisymm hz (hnon r hr)
  have h' := eventually_nhdsWithin_sign_eq_of_deriv_pos (hd t hnon r hr h₀) h₀
  obtain ⟨u,⟨hu,hn⟩,hq⟩ := (((hpos r hr).and self_mem_nhdsWithin).and
    (h'.filter_mono nhdsWithin_le_nhds)).exists
  rw [sign_pos hu,sign_neg (sub_neg.mpr (show u < t from hn))] at hq
  norm_num at hq

end Chambers.Beam
