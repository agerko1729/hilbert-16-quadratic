import ExactRest261
import CrowdNine261
import AscendFour261

/-! Residual upper bounds after exhausting all two-nest components
with one direction at infinity and all configurations with four cycles. -/
namespace Chambers
open Chambers.Affine

theorem two_nests_plus : plusCount unequalCounts = 9 :=
  (count_plus unequalCounts).symm.trans Dual.exact_nine

theorem exact_iff_three_centered : ExactCount ↔
    countOne 1 ≤ 13 ∧ countOne (-1) ≤ 34 ∧ countTwo (-1) ≤ 8 := by
  rw [exact_iff_occupied_centered,Dual.exact_nine]
  simp only [le_refl,true_and]

theorem exact_iff_three : ExactCount ↔
    plusCount equalCounts ≤ 13 ∧ minusCount equalCounts ≤ 34 ∧ minusCount unequalCounts ≤ 8 := by
  rw [exact_iff_occupied,two_nests_plus]
  simp only [le_refl,true_and]

theorem two_nests_minus_sufficient
    (h₁ : bins (-1) unequalCounts (2,1) ≤ 4)
    (h₂ : bins (-1) unequalCounts (3,2) ≤ 1)
    (h₃ : bins (-1) unequalCounts (3,1) ≤ 1) : countTwo (-1) ≤ 8 := by
  refine (Dual.bound_five (-1)).trans ?_
  rw [Ascend.minus_large,Ascend.minus_small]
  calc
    _ ≤ (4:Cardinal)+1+1+1+1 := by gcongr
    _ = 8 := by norm_num
end Chambers