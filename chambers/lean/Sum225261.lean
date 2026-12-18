import Sum209261
import PairsFourteen261
noncomputable section
namespace Chambers
open Chambers.Affine

theorem minus_twenty_eight : 28 ≤ countOne (-1) := by
  calc
    (28 : Cardinal.{0}) = 14+14 := by norm_num
    _ ≤ bins (-1) equalCounts (1,1) + bins (-1) equalCounts (2,2) :=
      add_le_add OneOrbit.three Pairs.Three.bound
    _ ≤ _ := bins_two (by norm_num)

theorem lower225 : 225 ≤ B2 := by
  rw [count_decomposition]
  calc
    (225:Cardinal.{0}) = 39 + 4*(13+28) + 2*(7+4) := by norm_num
    _ ≤ _ := by
      gcongr
      · exact Chart.empty_lower
      · exact plus_thirteen
      · exact minus_twenty_eight
      · exact Dual.seven_plus
      · exact Dual.four_minus

end Chambers
