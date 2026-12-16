module

public import FourCycles.AffineSearch
public import FourCycles.Main

@[expose] public section

/-!
# Hyperbolic maximizers with prescribed geometric data

Here we use Theorem 1.1 and Corollary 1.2 to specialize the local
search theorem to four cycles. No hyperbolicity is assumed for the
field being approximated.
-/

namespace FourCycles
open Set Filter AffineFamily
open scoped Topology
noncomputable section

def Field.hyperbolicMaximum (F : Field) : Prop :=
  F.cycles.encard = 4 ∧ ∀ Γ ∈ F.cycles, F.hyperbolic Γ

variable {F G : Field}

theorem hyperbolicMaximum_iff :
    F.hyperbolicMaximum ↔ 4 ≤ F.hyperbolicCycles.encard := by
  have hu := (theorem_1_1 F).2.1
  have hs : F.hyperbolicCycles ⊆ F.cycles := fun _ h => h.1
  constructor
  · rintro ⟨hc,h⟩
    rw [← hc]
    exact encard_mono fun Γ hΓ => ⟨hΓ,h Γ hΓ⟩
  · intro h
    have hf := finite_of_encard_le_coe (k := 4) ((encard_mono hs).trans hu)
    have he := hf.eq_of_subset_of_encard_le hs (hu.trans h)
    exact ⟨le_antisymm hu (h.trans (encard_mono hs)),fun _ hg => (he.symm.subset hg).2⟩

theorem isOpen_hyperbolicMaximum :
    IsOpen {c : Flow.Coeff | (Flow.field c).hyperbolicMaximum} := by
  apply isOpen_iff_mem_nhds.mpr
  intro c hc
  have he : Flow.coefficients (Flow.field c) = c := by funext i; fin_cases i <;> rfl
  have hn := Retention.hyperbolic_near (n := 4) (hyperbolicMaximum_iff.mp hc)
  rw [he] at hn
  filter_upwards [hn] with d hd
  exact hyperbolicMaximum_iff.mpr hd

/-- The reference F specifies the quadratic part, affine divergence and
normal velocity on the zero-divergence line. Even if the maximizer G
has real coordinates relative to F, rational parameters suffice to
approach it by hyperbolic maximizers with exactly the same data. -/
theorem rational_maxima_near (hg : SameData F G) (h : G.cycles.encard = 4)
    {U : Set Flow.Coeff} (hu : U ∈ 𝓝 (Flow.coefficients G)) :
    ∃ q : Fin 3 → ℚ, Flow.coefficients (family F (real q)) ∈ U ∧
      (family F (real q)).hyperbolicMaximum := by
  have hp : G.positiveDefinite := by
    by_contra hh
    have := corollary_1_2 G hh
    rw [h] at this
    norm_num at this
  have hf : Nonconstant F := by
    unfold Nonconstant
    rw [← hg.2.1]
    exact nonconstant_of_positive hp
  obtain ⟨q,hq,hn⟩ := local_search (n := 4) hf hg h.ge hu
  exact ⟨q,hq,hyperbolicMaximum_iff.mpr hn.self_of_nhds⟩

/-- Density holds even after fixing all three geometric data. -/
theorem closure_hyperbolicMaxima (F : Field) :
    closure {c : Flow.Coeff | SameData F (Flow.field c) ∧ (Flow.field c).hyperbolicMaximum} =
    closure {c : Flow.Coeff | SameData F (Flow.field c) ∧ (Flow.field c).cycles.encard = 4} := by
  refine Subset.antisymm (closure_mono fun _ h => ⟨h.1,h.2.1⟩) (closure_minimal ?_ isClosed_closure)
  rintro c ⟨hg,h⟩
  apply mem_closure_iff.mpr
  intro U ho hc
  have he : Flow.coefficients (Flow.field c) = c := by funext i; fin_cases i <;> rfl
  obtain ⟨q,hq,hm⟩ := rational_maxima_near hg h (ho.mem_nhds (he.symm ▸ hc))
  exact ⟨_,hq,same F (real q),hm⟩

end
end FourCycles
