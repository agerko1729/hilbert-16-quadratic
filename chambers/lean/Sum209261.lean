import Sum145261
import PairsOne261
import PairsTen261

open Set
noncomputable section
namespace Chambers
open Affine

theorem plus_thirteen : 13 ≤ countOne 1 := by
  calc
    (13 : Cardinal.{0}) = 7+6 := by norm_num
    _ ≤ bins 1 equalCounts (1,1) + bins 1 equalCounts (2,2) :=
      add_le_add OneOrbit.one Pairs.One.bound
    _ ≤ _ := bins_two (by norm_num)

theorem minus_twenty_four : 24 ≤ countOne (-1) := by
  calc
    (24 : Cardinal.{0}) = 14+10 := by norm_num
    _ ≤ bins (-1) equalCounts (1,1) + bins (-1) equalCounts (2,2) :=
      add_le_add OneOrbit.three Pairs.Ten.bound
    _ ≤ _ := bins_two (by norm_num)

theorem lower209 : 209 ≤ B2 := by
  rw [count_decomposition]
  calc
    (209:Cardinal.{0}) = 39 + 4*(13+24) + 2*(7+4) := by norm_num
    _ ≤ _ := by
      gcongr
      · exact Chart.empty_lower
      · exact plus_thirteen
      · exact minus_twenty_four
      · exact Dual.seven_plus
      · exact Dual.four_minus

end Chambers
