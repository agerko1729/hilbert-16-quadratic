import ExactIff261
import EmptyExact261

namespace Chambers
open Chambers.Affine

/-- Upper bounds on the occupied centered configurations suffice, and
    each of them is necessary. The empty part has already been counted. -/
theorem exact_iff_occupied_centered : ExactCount ↔
    countOne 1 ≤ 13 ∧ countOne (-1) ≤ 34 ∧
    countTwo 1 ≤ 9 ∧ countTwo (-1) ≤ 8 := by
  rw [exact_iff_centered,countEmpty_exact]
  simp only [le_refl,true_and]

/-- In the three-direction family the cyclic group acts on components. -/
theorem exact_iff_occupied : ExactCount ↔
    plusCount equalCounts ≤ 13 ∧ minusCount equalCounts ≤ 34 ∧
    plusCount unequalCounts ≤ 9 ∧ minusCount unequalCounts ≤ 8 := by
  rw [exact_iff_upper,countEmpty_exact]
  simp only [le_refl,true_and]

end Chambers
