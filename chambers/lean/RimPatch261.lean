import RimSpeed261
import RimTake261

/-! Isolated stalls of an inverse ordinate graph are removable
for quantities with a continuous rate in the ordinate variable. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel.Face
variable {B : Face} {f : Coeff} {K : Set Plane} {b e t A w d : ℝ} {h : Guard f K}

theorem rem_deriv {u D : ℝ → ℝ} (hc : ContinuousAt u t) (hd : ContinuousAt D t)
    (he : ∀ᶠ s in 𝓝 t, s≠t → HasDerivAt u (D s) s) : HasDerivAt u (D t) t := by
  let S := {s | HasDerivAt u (D s) s}
  have hS : DifferentiableOn ℝ u S := fun s hs => hs.differentiableAt.differentiableWithinAt
  have hp : S ∈ 𝓝[>] t := by
    filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs ht
    exact hs ht.ne'
  have hn : S ∈ 𝓝[<] t := by
    filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs ht
    exact hs ht.ne
  have hlim (s : Set ℝ) (hs : S ∈ 𝓝[s] t) : Tendsto (deriv u) (𝓝[s] t) (𝓝 (D t)) := by
    apply (hd.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [hs] with r hr
    exact hr.deriv.symm
  have ha := hasDerivWithinAt_Ici_of_tendsto_deriv hS hc.continuousWithinAt hp (hlim _ hp)
  have hb := hasDerivWithinAt_Iic_of_tendsto_deriv hS hc.continuousWithinAt hn (hlim _ hn)
  exact (ha.union hb).hasDerivAt (by simp)

theorem Ridge.patch (g : Ridge B h b) (v : B.Vertical f A w d) (he : e≠0)
    (hf : (zeros f).Finite) {u D : ℝ → ℝ}
    (hc : ContinuousOn u (Ioo 0 (B.radius h b))) (hd : ContinuousOn D (Ioo 0 (B.radius h b)))
    (hr : ∀ t ∈ Ioo 0 (B.radius h b), B.X (vel f (g.take he t)) ≠ 0 → HasDerivAt u (D t) t)
    (ht : t ∈ Ioo 0 (B.radius h b)) : HasDerivAt u (D t) t := by
  have hI := isOpen_Ioo.mem_nhds ht
  refine rem_deriv (hc.continuousAt hI) (hd.continuousAt hI) ?_
  let S := (B.X '' zeros f) \ {t}
  have hS : IsClosed S := ((hf.image B.X).subset sdiff_subset).isClosed
  have hn : t∉S := by simp [S]
  filter_upwards [hS.isOpen_compl.mem_nhds hn,hI] with t' hw ht' hne
  have hq := g.spec he (Ioo_subset_Icc_self ht')
  have hv : vel f (g.take he t') ≠ 0 := fun hh => hw ⟨⟨_,hh,hq.2⟩,hne⟩
  apply hr _ ht'
  exact right_ne_zero_of_mul (g.normal v he hq.1 (hq.2.trans_lt ht'.2) hv).ne'

end Chambers.Wheel.Face
