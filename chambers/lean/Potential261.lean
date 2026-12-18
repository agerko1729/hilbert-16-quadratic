import Track261
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.LinearCombination

/-! A family of gradients of cubic potentials on the hemisphere.
The coefficients of the affine linear terms are equal. -/
noncomputable section
namespace Chambers
namespace Potential

def params (a b c d k l e : ℝ) : Coeff :=
  ![k, e, 0, a-2*k, 2*b-2*l, c, l, 0, e, b, 2*c-2*k, d-2*l]

def value (a b c d k l e : ℝ) (z : Space) : ℝ :=
  (a/3)*z.1.1^3 + b*z.1.1^2*z.1.2 + c*z.1.1*z.1.2^2 + (d/3)*z.1.2^3 +
    (k*z.1.1 + l*z.1.2)*z.2^2 - (e/3)*z.2^3

theorem continuous_value (a b c d k l e : ℝ) : Continuous (value a b c d k l e) := by
  unfold value
  fun_prop

set_option maxHeartbeats 1200000 in
theorem gradient (a b c d k l e : ℝ) (z : ℝ → Space) (u : Space) (t : ℝ)
    (_hd : z t ∈ disk) (ht : dot (z t) u = 0) (hz : HasDerivAt z u t) :
    HasDerivAt (value a b c d k l e ∘ z)
      (dot (compact (params a b c d k l e) (z t)) u) t := by
  have hx : HasDerivAt (fun s => (z s).1.1) u.1.1 t := by
    simpa using hz.hasFDerivAt.fst.fst.hasDerivAt
  have hy : HasDerivAt (fun s => (z s).1.2) u.1.2 t := by
    simpa using hz.hasFDerivAt.fst.snd.hasDerivAt
  have hw : HasDerivAt (fun s => (z s).2) u.2 t := by
    simpa using hz.hasFDerivAt.snd.hasDerivAt
  have h₁ := (hx.pow 3).const_mul (a/3)
  have h₂ := ((hx.pow 2).const_mul b).mul hy
  have h₃ := (hx.const_mul c).mul (hy.pow 2)
  have h₄ := (hy.pow 3).const_mul (d/3)
  have h₅ := ((hx.const_mul k).add (hy.const_mul l)).mul (hw.pow 2)
  have h₆ := (hw.pow 3).const_mul (e/3)
  have hh := (((((h₁.add h₂).add h₃).add h₄).add h₅).sub h₆)
  convert hh using 1 <;> try rfl
  unfold dot compact
  generalize radial (params a b c d k l e) (z t) = r
  simp [params,hom]
  unfold dot at ht
  linear_combination (-r - 2*k*(z t).1.1 - 2*l*(z t).1.2 + e*(z t).2)*ht

end Potential
end Chambers
