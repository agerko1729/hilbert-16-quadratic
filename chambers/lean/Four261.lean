import Field261
import FourCycles.Field

/-! Explicit conversion to the coefficient convention of FourCycles. -/
noncomputable section
namespace Chambers

def field (f : Coeff) : FourCycles.Field :=
  ⟨⟨f 3,f 4,f 5,f 1,f 2,f 0⟩, ⟨f 9,f 10,f 11,f 7,f 8,f 6⟩⟩

open FourCycles in
theorem field_eval (f : Coeff) (p : Plane) : (field f).eval p = vel f p := by
  apply Prod.ext <;> simp only [field,Field.eval,Poly.eval,vel,hom] <;> ring

open FourCycles in
theorem field_det (f : Coeff) (p : Plane) : (field f).det p = det f p := by
  unfold Field.det Poly.dx Poly.dy field det
  dsimp only
  ring

open FourCycles in
theorem field_trace (f : Coeff) (p : Plane) : (field f).trace p = tr f p := by
  unfold Field.trace Poly.dx Poly.dy field tr
  dsimp only
  ring

open FourCycles in
theorem field_T (f : Coeff) (p : Plane) : (field f).T p = ang f p := by
  unfold Field.T Field.quad Poly.eval Poly.quad field ang hom
  dsimp only
  ring

end Chambers
