import ReedStop261

/-! The first focal quantity under oscillator
    coordinate changes. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Reed
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
namespace Rotate
open Focus.General
def mul (z w:Plane):Plane:=(z.1*w.1-z.2*w.2,z.2*w.1+z.1*w.2)
def bar (z:Plane):Plane:=(z.1,-z.2)
def square (z:Plane):ℝ:=z.1^2+z.2^2
def choose (P:Plane→Plane):Quad:=
  let a:=P (1,0)
  let b:=P (0,1)
  let c:=P (1,1)-a-b
  ⟨a.1,c.1,b.1,a.2,c.2,b.2⟩
theorem square_pos {z:Plane} (hz:z≠0):0<square z:=by
  unfold square
  rcases not_and_or.mp (show ¬(z.1=0 ∧ z.2=0) from fun h=>hz (Prod.ext h.1 h.2)) with h|h <;>positivity
theorem back (z w:Plane) (k:ℝ):mul (bar z) (k • mul z w)=(square z*k) • w:=by
  ext <;>simp [mul,bar,square] <;>ring
theorem weight (Q:Quad) (k:ℝ):D4 (choose fun w=>k • wave Q w)=k^2*D4 Q:=by
  simp [D4_formula,choose,wave];ring
theorem turn (Q:Quad) (z:Plane):D4 (choose fun w=>mul (bar z) (wave Q (mul z w)))=square z^3*D4 Q:=by
  simp [D4_formula,choose,wave,mul,bar,square];ring
theorem transfer {Q R:Quad} {z:Plane} (hz:z≠0) {k:ℝ}
    (h:∀ w,wave Q (mul z w)=k • mul z (wave R w)):square z*D4 Q=k^2*D4 R:=by
  have he:=turn Q z
  simp only [h,back,weight] at he
  apply mul_left_cancel₀ (pow_ne_zero 2 (square_pos hz).ne')
  linear_combination -he
end Rotate
end Chambers.Sct.Jump.Reed
