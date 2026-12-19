import CrestFour261
import SkiesHazelSingles261

namespace Chambers.Last
theorem three_bounds
    (h₁ : tally 1 2 0 ≤ 2) (h₂ : tally 1 1 3 ≤ 1)
    (h₃ : tally 2 2 0 ≤ 2) : ExactCount :=
  four_bounds h₁ Skies.Median.singles h₂ h₃
end Chambers.Last
