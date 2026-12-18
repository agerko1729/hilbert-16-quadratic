module

public import FourCycles.ShiPersistence
public import FourCycles.Conclusion

@[expose] public section

/-! # The explicit Shi witness is an interior maximizer -/

namespace FourCycles.Shi
open Filter Set
open scoped Topology

/-- The four-cycle configuration persists throughout a neighborhood
in all twelve coefficients, including both constant terms. -/
theorem maximal_near :
    ∀ᶠ c in 𝓝 (Flow.coefficients field),
      (Flow.field c).cycles.encard = 4 ∧ ThreeOne (Flow.field c) := by
  filter_upwards [persistent_four_cycles] with c hc
  obtain ⟨_,hu,hd⟩ := theorem_1_1 (Flow.field c)
  exact ⟨le_antisymm hu hc,hd (le_antisymm hu hc)⟩

/-- The same interior statement with the point-isolation definition
of limit cycle used in the independent ODE formulation. -/
theorem interior_maximizer :
    Flow.coefficients field ∈ interior {c : Flow.Coeff |
      (QuadraticODE.cycles (Flow.field c).eval).encard = 4 ∧
      QuadraticODE.distribution (Flow.field c).eval} := by
  simp only [QuadraticODE.cycles_eq,QuadraticODE.distribution_eq]
  exact mem_interior_iff_mem_nhds.mpr maximal_near

end FourCycles.Shi
