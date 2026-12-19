import CrestThree261
import InletEnd261
import LastAdd261
open Set
noncomputable section
namespace Chambers.Last
open Chambers.Affine

/-- Sufficient estimates for the two remaining layers. The indices
record the number of periodic orbits, nonsaddle equilibria and saddles. -/
theorem seven_bounds
    (h₁:tally 1 2 0≤2) (h₂:tally 1 3 1≤4) (h₃:tally 1 2 2≤6) (h₄:tally 1 1 3≤1)
    (h₅:tally 2 2 0≤2) (h₆:tally 2 3 1≤3) (h₇:tally 2 1 3≤3):ExactCount:=
  exact_iff_pairs.mpr ⟨single h₁ h₂ h₃ h₄,double h₅ h₆ Sct.Inlet.doubles_count h₇⟩

end Chambers.Last