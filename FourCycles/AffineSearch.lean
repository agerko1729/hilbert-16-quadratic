module

public import FourCycles.AffineCoordinates

@[expose] public section

/-!
# A local search theorem with three fixed geometric data

The coefficients in the neighborhood can be constrained in all
twelve directions. The threshold counts distinct isolated orbits.
This module is independent of the upper bound.
-/

namespace FourCycles.AffineFamily
open Set Filter Retention
open scoped Topology
noncomputable section

variable {F G : Field}

/-- In particular, the nonconstant-divergence hypothesis of the
coordinate theorem is automatic in the positive definite case. -/
theorem nonconstant_of_positive (h : F.positiveDefinite) : Nonconstant F := by
  by_contra hc
  obtain ⟨hx,hy⟩ := not_or.mp hc
  have hz (z : Plane) : F.quad.trace z = 0 := by
    have he : F.quad.trace z = (divergence F).x*z.1 + (divergence F).y*z.2 := by
      dsimp [Field.trace,Field.quad,Poly.quad,Poly.dx,Poly.dy,divergence]
      ring
    rw [he,not_not.mp hx,not_not.mp hy,zero_mul,zero_mul,add_zero]
  obtain ⟨z,hn,he⟩ : ∃ z : Plane, z ≠ 0 ∧ F.quad.X.dy z = 0 := by
    by_cases he : F.X.xy = 0
    · exact ⟨(1,0),by simp [Prod.ext_iff],by simp [Field.quad,Poly.quad,Poly.dy,he]⟩
    · exact ⟨(2*F.X.yy,-F.X.xy),by simp [Prod.ext_iff,he],
        by dsimp [Field.quad,Poly.quad,Poly.dy]; ring⟩
  have ht := hz z
  have hd := h z hn
  unfold Field.trace at ht
  unfold Field.H Field.det at hd
  rw [he,zero_mul,sub_zero] at hd
  nlinarith only [hd,ht,sq_nonneg (F.quad.X.dx z - F.quad.Y.dy z)]

/-- Every finite count is matched or exceeded by a rational parameter
in any prescribed coefficient neighborhood. The new hyperbolic count
persists for arbitrary nearby fields, even outside the family. -/
theorem local_search (hf : Nonconstant F) (hg : SameData F G)
    {n : ℕ} (hn : (n : ℕ∞) ≤ G.cycles.encard)
    {U : Set Flow.Coeff} (hu : U ∈ 𝓝 (Flow.coefficients G)) :
    ∃ q : Fin 3 → ℚ, Flow.coefficients (family F (real q)) ∈ U ∧
      ∀ᶠ c in 𝓝 (Flow.coefficients (family F (real q))),
        (n : ℕ∞) ≤ (Flow.field c).hyperbolicCycles.encard := by
  obtain ⟨p,rfl,_⟩ := (classification hf).mp hg
  obtain ⟨q,hq,hn'⟩ := approximate dense hn ((continuous F).continuousAt.preimage_mem_nhds hu)
  exact ⟨q,hq,hyperbolic_near hn'⟩

/-- The arbitrary real field on the left is specified only by its
geometric data and membership in an open set. On the right the
perturbing affine function has three rational coefficients. -/
theorem constrained_sup (hf : Nonconstant F) {U : Set Flow.Coeff} (hu : IsOpen U) :
    (⨆ G : Field, ⨆ _ : SameData F G, ⨆ _ : Flow.coefficients G ∈ U, G.cycles.encard) =
      ⨆ q : Fin 3 → ℚ, ⨆ _ : Flow.coefficients (family F (real q)) ∈ U,
        (family F (real q)).hyperbolicCycles.encard := by
  refine Eq.trans ?_ (rational_sup F (hu.preimage (continuous F)))
  apply le_antisymm
  · refine iSup_le fun G => iSup_le fun hg => iSup_le fun hG => ?_
    obtain ⟨p,rfl,_⟩ := (classification hf).mp hg
    exact le_iSup₂_of_le p hG le_rfl
  · exact iSup₂_le fun p hp => le_iSup_of_le (family F p)
      (le_iSup₂_of_le (same F p) hp le_rfl)

end
end FourCycles.AffineFamily
