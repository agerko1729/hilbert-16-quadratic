import CrestRemaining261
import WakeEnd261
namespace Chambers.Last
theorem six_bounds
    (h₁:tally 1 2 0≤2) (h₂:tally 1 3 1≤4) (h₄:tally 1 1 3≤1)
    (h₅:tally 2 2 0≤2) (h₆:tally 2 3 1≤3) (h₇:tally 2 1 3≤3):ExactCount:=
  seven_bounds h₁ h₂ Sct.Inlet.singles_count h₄ h₅ h₆ h₇
end Chambers.Last