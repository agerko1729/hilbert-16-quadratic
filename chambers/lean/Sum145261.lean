import OneOrbit261
import ChartLower261
import DualNine261
import Sum143261

noncomputable section
namespace Chambers
open Chambers.Affine

theorem lower145 : 145 ≤ B2 := by
  rw [count_decomposition]
  calc
    (145:Cardinal.{0}) = 39 + 4*(7+14) + 2*(7+4) := by norm_num
    _ ≤ _ := by
      gcongr
      · exact Chart.empty_lower
      · exact OneOrbit.one.trans bins_le
      · exact OneOrbit.three.trans bins_le
      · exact Dual.seven_plus
      · exact Dual.four_minus

end Chambers
