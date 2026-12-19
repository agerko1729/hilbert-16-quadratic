import HingePierEnd261
import CrestSix261
namespace Chambers.Last
theorem five_bounds
    (h₁:tally 1 2 0≤2) (h₂:tally 1 3 1≤4) (h₃:tally 1 1 3≤1)
    (h₄:tally 2 2 0≤2) (h₅:tally 2 3 1≤3):ExactCount:=
  six_bounds h₁ h₂ h₃ h₄ h₅ Hinge.Pier.upper
end Chambers.Last