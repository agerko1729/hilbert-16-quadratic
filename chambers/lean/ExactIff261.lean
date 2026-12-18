import Sum261261
import Mathlib.SetTheory.Cardinal.Order

open Set
noncomputable section
namespace Chambers
open Chambers.Affine

private theorem rise {c : Cardinal.{0}} {n : ℕ} (h : ↑n < c) : (↑(n+1) : Cardinal) ≤ c := by
  rw [Nat.cast_add,Nat.cast_one,←Cardinal.succ_natCast]
  exact Order.succ_le_of_lt h

/-- Five necessary and sufficient coverage bounds. -/
theorem exact_iff_centered : ExactCount ↔ countEmpty ≤ 39 ∧
    countOne 1 ≤ 13 ∧
    countOne (-1) ≤ 34 ∧
    countTwo 1 ≤ 9 ∧
    countTwo (-1) ≤ 8 := by
  constructor
  · intro h
    have e : B2 = 261 := h
    refine ⟨?_,?_,?_,?_,?_⟩
    · by_contra! hn
      have hu : 40 ≤ countEmpty := rise (n:=39) hn
      have hl : (40 : Cardinal.{0}) + 4*(13+34) + 2*(9+8) ≤ B2 := by
        rw [count_decomposition]
        gcongr
        all_goals first | exact hu | exact plus_thirteen | exact minus_thirty_four | exact Dual.nine_plus | exact Dual.eight_minus
      rw [e] at hl
      norm_num at hl
    · by_contra! hn
      have hu : 14 ≤ countOne 1 := rise (n:=13) hn
      have hl : (39 : Cardinal.{0}) + 4*(14+34) + 2*(9+8) ≤ B2 := by
        rw [count_decomposition]
        gcongr
        all_goals first | exact hu | exact Chart.empty_lower | exact minus_thirty_four | exact Dual.nine_plus | exact Dual.eight_minus
      rw [e] at hl
      norm_num at hl
    · by_contra! hn
      have hu : 35 ≤ countOne (-1) := rise (n:=34) hn
      have hl : (39 : Cardinal.{0}) + 4*(13+35) + 2*(9+8) ≤ B2 := by
        rw [count_decomposition]
        gcongr
        all_goals first | exact hu | exact Chart.empty_lower | exact plus_thirteen | exact Dual.nine_plus | exact Dual.eight_minus
      rw [e] at hl
      norm_num at hl
    · by_contra! hn
      have hu : 10 ≤ countTwo 1 := rise (n:=9) hn
      have hl : (39 : Cardinal.{0}) + 4*(13+34) + 2*(10+8) ≤ B2 := by
        rw [count_decomposition]
        gcongr
        all_goals first | exact hu | exact Chart.empty_lower | exact plus_thirteen | exact minus_thirty_four | exact Dual.eight_minus
      rw [e] at hl
      norm_num at hl
    · by_contra! hn
      have hu : 9 ≤ countTwo (-1) := rise (n:=8) hn
      have hl : (39 : Cardinal.{0}) + 4*(13+34) + 2*(9+9) ≤ B2 := by
        rw [count_decomposition]
        gcongr
        all_goals first | exact hu | exact Chart.empty_lower | exact plus_thirteen | exact minus_thirty_four | exact Dual.nine_plus
      rw [e] at hl
      norm_num at hl
  rintro ⟨a,b,c,d,e⟩
  refine le_antisymm ?_ lower261
  rw [count_decomposition]
  calc
    _ ≤ (39 : Cardinal.{0}) + 4*(13+34) + 2*(9+8) := by gcongr
    _ = _ := by norm_num

theorem exact_iff_upper : ExactCount ↔ countEmpty ≤ 39 ∧
    plusCount equalCounts ≤ 13 ∧ minusCount equalCounts ≤ 34 ∧
    plusCount unequalCounts ≤ 9 ∧ minusCount unequalCounts ≤ 8 := by
  rw [exact_iff_centered]
  simp only [countOne,countTwo,count_plus,count_minus]

end Chambers
