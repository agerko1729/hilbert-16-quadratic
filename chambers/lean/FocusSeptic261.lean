import FocusSlice261
import DualFocus261

/-! The third focal quantity when the first vanishes.
The factor h times phase is shared with the second quantity. -/
noncomputable section
namespace FourCycles.Focus.General
variable (A B X Y h : ℝ)

def multiplier := (80-7*h)*(A^2+B^2) + (5-h)*24*h*(3*A*X+B*Y)
   + (-540-2043*h-462*h^2+177*h^3)*X^2 + (-540-1563*h-78*h^2+81*h^3)*Y^2

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 24000 in
theorem D8_slice : D8 (slice A B X Y h) = h * phase A B X Y * multiplier A B X Y h / 36864 := by
  apply mul_left_cancel₀ (show (128:ℝ) ≠ 0 by norm_num)
  rw [contraction]
  simp [dot,Finset.sum_range_succ,row5,row6,row7,row8,dual6,dual7,dual,coeff,J5,solve5,J4,solve4,J3,solve3,c2,slice,phase,multiplier]
  ring

end FourCycles.Focus.General
