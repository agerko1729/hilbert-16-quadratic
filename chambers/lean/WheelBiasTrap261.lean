import WheelBarrier261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
variable {α : Type*} [TopologicalSpace α] {x : ℝ → α} {V : Set α} {a b : ℝ}

/-- A boundary cannot be reached from the open side. -/
theorem no_exit (hv : IsOpen V) (hc : Continuous x)
    (he : ∀ t, x t ∈ closure V → x t ∉ V → ∀ᶠ u in 𝓝[<] t, x u ∉ closure V)
    (hp : x a ∈ V) (ht : a ≤ b) : x b ∈ V := by
  by_contra hh
  let T := Icc a b ∩ (x ⁻¹' Vᶜ)
  have hT : IsCompact T := isCompact_Icc.inter_right (hv.isClosed_compl.preimage hc)
  obtain ⟨t,⟨ht,hm⟩,hl⟩ := hT.exists_isLeast ⟨b,⟨ht,le_rfl⟩,hh⟩
  have ha : a < t := lt_of_le_of_ne ht.1 (by rintro rfl; exact hm hp)
  have hu : ∀ᶠ s in 𝓝[<] t, x s ∈ closure V := by
    filter_upwards [Ioo_mem_nhdsLT ha] with s hs
    apply subset_closure
    by_contra hn
    exact hs.2.not_ge (hl ⟨⟨hs.1.le,hs.2.le.trans ht.2⟩,hn⟩)
  have hj := isClosed_closure.mem_of_tendsto ((hc.tendsto t).mono_left nhdsWithin_le_nhds) hu
  obtain ⟨s,hs,hn⟩ := (hu.and (he t hj hm)).exists
  exact hn hs

theorem no_entry (hv : IsOpen V) (hc : Continuous x)
    (he : ∀ t, x t ∈ closure V → x t ∉ V → ∀ᶠ u in 𝓝[>] t, x u ∉ closure V)
    (hp : x b ∈ V) (ht : a ≤ b) : x a ∈ V := by
  let y := fun s => x (-s)
  have hh (t : ℝ) : Tendsto (fun u : ℝ => -u) (𝓝[<] t) (𝓝[>] (-t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_neg.tendsto t).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun u h => show -t < -u from neg_lt_neg (show u<t from h)⟩
  have hm : y (-a) ∈ V := no_exit hv (hc.comp continuous_neg)
    (fun t h h' => (hh t).eventually (he _ h h')) (by simpa [y] using hp) (neg_le_neg ht)
  simpa [y] using hm

namespace Guard
variable {g : Coeff} {d : ℝ} {K : Set Plane} {z : ℝ → Space}
variable (h : Guard g K) (hz : Trajectory (bias g d) z)
include h hz

theorem run_fwd (hd : d<0) (hw : 0 < (z a).2) (hp : affine (z a) ∈ inner K)
    (ht : a ≤ b) : affine (z b) ∈ inner K :=
  no_exit (x:=affine ∘ z) (inner_open h.finiteSize.isClosed) (affine_cont hz hw)
    (fun t hc hn => h.past hz hd (hz.height_pos hw t) ((h.closure_cases hc).resolve_left hn)) hp ht

theorem run_bwd (hd : 0<d) (hw : 0 < (z b).2) (hp : affine (z b) ∈ inner K)
    (ht : a ≤ b) : affine (z a) ∈ inner K :=
  no_entry (x:=affine ∘ z) (inner_open h.finiteSize.isClosed) (affine_cont hz hw)
    (fun t hc hn => h.future hz hd (hz.height_pos hw t) ((h.closure_cases hc).resolve_left hn)) hp ht

end Guard
end Chambers.Wheel
