import Axial261
import Lyapunov261
import Mathlib.Tactic.FinCases

/-! An unconditional lower bound for the actual coefficient-space count.
The fields are gradients, a fact used to handle the closure in the
definition of the discriminant. -/
open Set
noncomputable section
namespace Chambers

namespace Potential
theorem mem {a b c d k l e : ℝ} (h₁ : ¬badFinite (params a b c d k l e))
    (h₂ : ¬badInfinity (params a b c d k l e)) : params a b c d k l e ∈ U :=
  Lyap.mem_of_gradient h₁ h₂ (continuous_value a b c d k l e).continuousOn
    (gradient a b c d k l e)

theorem axial_sample {a h k e : ℝ} {q : Profile}
    (cert : ¬badFinite (axial a h k e) ∧ ¬badInfinity (axial a h k e) ∧
      profile (axial a h k e) = q) : ∃ f ∈ U, profile f = q :=
  ⟨axial a h k e, mem cert.1 cert.2.1, cert.2.2⟩

def rows : Fin 15 → Profile := ![
  (1,0,0,0),
  (3,0,0,0),
  (3,2,0,0),
  (1,1,0,1),
  (1,1,1,0),
  (3,1,0,1),
  (3,1,1,0),
  (3,3,0,1),
  (3,3,1,0),
  (1,0,1,1),
  (3,0,1,1),
  (1,2,1,1),
  (3,2,1,1),
  (3,1,1,2),
  (3,1,2,1)]

set_option maxRecDepth 4096 in
theorem distinct_rows : Function.Injective rows := by
  unfold Function.Injective rows
  decide +kernel

theorem realized (i : Fin 15) : ∃ f ∈ U, profile f = rows i := by
  fin_cases i
  · exact axial_sample sample0010
  · exact axial_sample sample0030
  · exact axial_sample sample0230
  · exact axial_sample sample1110
  · exact axial_sample sample1111
  · exact axial_sample sample1130
  · exact axial_sample sample1131
  · exact axial_sample sample1330
  · exact axial_sample sample1331
  · exact axial_sample sample2011
  · exact axial_sample sample2031
  · exact axial_sample sample2211
  · exact axial_sample sample2231
  · exact axial_sample sample3131
  · exact axial_sample sample3132

end Potential

theorem gradient_lower_bound : 15 ≤ B2 :=
  profile_lower 15 Potential.rows Potential.distinct_rows Potential.realized

end Chambers
