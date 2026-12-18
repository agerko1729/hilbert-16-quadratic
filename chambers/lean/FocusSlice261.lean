import Oscillator261

/-! Factored higher focal quantities on the locus D4 = 0. -/
noncomputable section
namespace FourCycles.Focus.General
variable (A B X Y h : ℝ)

def slice : Quad :=
  let x := (A+(1+h)*X)/4
  let y := (-B+(1+h)*Y)/4
  ⟨x,h*Y-2*y,X-x,Y-y,h*X-2*x,y⟩

def phase := A*(Y^3-3*X^2*Y)+B*(X^3-3*X*Y^2)

theorem D4_slice : D4 (slice A B X Y h) = 0 := by
  rw [D4_formula]
  dsimp [slice]
  ring

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem D6_slice : D6 (slice A B X Y h) = h * (5-h) * phase A B X Y / 192 := by
  norm_num [D6,mean6,coeff,J5,solve5,J4,solve4,J3,solve3,c2,slice,phase]
  ring

end FourCycles.Focus.General
