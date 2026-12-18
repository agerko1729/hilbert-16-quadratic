import SecEdgePair261
import SecCaseRise261

/-! The positive-through-node rotation families all
reach one of the two order-two walls. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.SecPair.Base
variable {P : Base} {f : Coeff}

theorem Good.cover (h : P.Good) (hf : P.Carry f) : Face.reaches f := by
  obtain ⟨F,a,b,hF,hab,ha,hf,hb,h⟩ := h.exit (hf.ready.negative h.trace) hf
  let S := Icc a b ∩ (first ∘ F) ⁻¹' Ici 0
  have hc := cont_first.comp hF
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_Ici.preimage hc)
  obtain ⟨t,⟨ht,ht'⟩,ht''⟩ := hS.exists_isLeast ⟨b,right_mem_Icc.mpr hab,hb⟩
  have ha' : a<t := ht.1.lt_of_ne (by rintro rfl;exact ha.not_ge ht')
  have h₁ : ∀ u∈Ico a t,(F u).first<0 := by
    intro u hu
    by_contra! hn
    exact hu.2.not_ge (ht'' ⟨⟨hu.1,hu.2.le.trans ht.2⟩,hn⟩)
  have hv : ∀ᶠ u in 𝓝[<] t,(F u).first<0 ∧ (F u).Carry f := by
    have he : ∀ u∈Ico a t,(F u).Ready := fun u hu =>
      (h u ⟨hu.1,hu.2.le.trans ht.2⟩).ready (h₁ _ hu)
    filter_upwards [Ioo_mem_nhdsLT ha'] with u hu
    have hh : u∈Ico a t := ⟨hu.1.le,hu.2⟩
    exact ⟨h₁ _ hh,(carry_line isPreconnected_Ico hF.continuousOn he ⟨le_rfl,ha'⟩ hh).mp hf⟩
  have he : (F t).Edge :=
    ⟨(h t ht).valid,(h t ht).trace,(le_of_tendsto ((hc.tendsto t).mono_left nhdsWithin_le_nhds)
      (hv.mono fun _ hu => hu.1.le)).antisymm ht'⟩
  exact Face.edge_reaches he (he.limits (((hF.tendsto t).mono_left nhdsWithin_le_nhds).frequently hv.frequently))

end Chambers.SecPair.Base
