import SpokeLane261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Spoke
open Chambers.Wheel Chambers.Affine Node.Elliptic
variable {f k g : Coeff} {r : ℝ} {K : Set Plane}
theorem Double.germ (h : Double k) : ∃f,Related f k := h.traced.strong_germ h.rotor.base h.trace h.inf
theorem Double.active (h : Double k) : Active k := h.traced.strong_active h.rotor.base h.trace
theorem Double.wall (h : Related f k) {W : Set Coeff} (hW : IsPreconnected W)
    (hh : ∀g∈W, Double g) (hk : k∈W) (hg : g∈W) : Related f g :=
  h.strong_wall hW (fun x hx => ⟨(hh x hx).rotor.base,(hh x hx).trace,(hh x hx).inf,(hh x hx).traced⟩) hk hg
theorem by_count (h : (sizes f 0).2=2) : Pair f 0 := by
  have hn : ¬((field f).nest 0).Subsingleton := by
    rw [←encard_le_one_iff_subsingleton]
    change ¬(sizes f 0).2≤1
    rw [h];norm_num
  obtain ⟨G,hG,H,hH,hne⟩ := Set.not_subsingleton_iff.mp hn
  exact ⟨G,H,hG.1.1,hG.2.2,hH.1.1,hH.2.2,hne⟩
theorem window (h : Guard f K) (hp : (field f).PeriodicOrbit K)
    (hk : (field f).hyperbolic K) (hr : 0<r) (hm : Wheel.peg r∈rim K)
    {I : Set ℝ} (hi : IsOpen I) (he : r∈I) :
    ∀ᶠ g in 𝓝 f, (∀G, (field g).PeriodicOrbit G → FourCycles.Surrounds G 0) → 0<det g 0 → Rotor g →
      ∃ s∈I, 0<s ∧ ∃ G, (field g).PeriodicOrbit G ∧ Guard g G ∧ Wheel.peg s∈rim G := by
  let S := {p : Plane | p.2≠0 ∨ p.1<0 ∨ p.1∈I}
  have ho : IsOpen S := (isOpen_ne_fun continuous_snd continuous_const).union
    ((isOpen_lt continuous_fst continuous_const).union (hi.preimage continuous_fst))
  have hs : K⊆S := by
    intro p hx
    by_cases hy : p.2=0
    swap;exact .inl hy
    rcases lt_or_ge p.1 0 with ha|ha
    · exact .inr (.inl ha)
    have hv : 0<p.1 := ha.lt_of_ne (fun hh => h.nonzero hx (Prod.ext hh.symm hy))
    have hz : Wheel.peg p.1=p := Prod.ext rfl hy.symm
    have ht := peg_unique hv hr (hz.symm ▸ h.orbit_rim hp hx) hm
    exact .inr (.inr (ht.symm ▸ he))
  obtain ⟨_,_,_,hh⟩ := Capture.uniform hk hp ho hs
  filter_upwards [(physical_params.tendsto f).eventually hh] with g hg hS hd hR
  simp only [FourCycles.Flow.field_coefficients] at hg
  obtain ⟨G,hG,_,hx,_⟩ := hg
  have hB := periodic_guard hR hd hG.1 (hS _ hG.1)
  obtain ⟨s,hs,hr⟩ := hB.peg
  have he : s∈I := ((hx hr.1).resolve_left fun he => he rfl).resolve_left hs.not_gt
  exact ⟨s,he,hs,G,hG.1,hB,hr⟩

end Chambers.Spoke