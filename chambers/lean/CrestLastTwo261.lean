import CrestLastThree261
import PorticoDone261

namespace Chambers.Last
theorem two_bounds
    (h₁ : tally 1 2 0 ≤ 2)
    (h₂ : tally 2 2 0 ≤ 2) : ExactCount :=
  three_bounds h₁ Portico.upper h₂
end Chambers.Last
