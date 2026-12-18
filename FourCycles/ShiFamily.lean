module

public import FourCycles.TwoFocus
public import FourCycles.ShiPersistence

@[expose] public section

/-! # A five-parameter family through the Shi witness -/

namespace FourCycles.Shi
open Set Filter TwoFocus
open scoped Topology
noncomputable section

/-- Parameter order is the common linear diagonal followed by the two
free quadratic coefficients of each component, in (y,x) coordinates. -/
def base : TwoFocus.Params := ![ν,-b,1,a,-10]

theorem form_base : TwoFocus.form base = field := rfl

theorem regular_base : Regular base := by
  unfold Regular
  rw [form_base]
  norm_num [base,field,Field.trace,Field.det,Poly.dx,Poly.dy,ν,a,b,δ,ε]

theorem regular_near : ∀ᶠ p in 𝓝 base, Regular p := by
  have ht (z : Plane) : Continuous (fun p => (TwoFocus.form p).trace z) := by
    unfold TwoFocus.form Field.trace Poly.dx Poly.dy
    fun_prop
  have hd (z : Plane) : Continuous (fun p => (TwoFocus.form p).det z) := by
    unfold TwoFocus.form Field.det Poly.dx Poly.dy
    fun_prop
  have ho := regular_base
  exact ((continuous_apply 0).continuousAt.eventually_lt continuousAt_const ho.1).and
    ((((ht 0).pow 2).continuousAt.eventually_lt (hd 0).continuousAt ho.2.1).and
      (((hd (1,0)).continuousAt.eventually_lt ((ht (1,0)).pow 2).continuousAt ho.2.2.1).and
        (((ht (1,0)).pow 2).continuousAt.eventually_lt
          (continuousAt_const.mul (hd (1,0)).continuousAt) ho.2.2.2)))

theorem family_lower :
    ∀ᶠ p in 𝓝 base, Regular p ∧ 4 ≤ (TwoFocus.form p).cycles.encard := by
  have h := persistent_four_cycles
  rw [← form_base] at h
  exact regular_near.and (TwoFocus.coefficients_continuous.continuousAt.eventually h)

/-- Every point of a ball in five real parameters gives at least four
cycles. By `TwoFocus.rigid`, different points are inequivalent under
invertible affine changes of coordinates and constant time rescaling. -/
theorem family_ball :
    ∃ ε > (0:ℝ), ∀ p ∈ Metric.ball base ε,
      Regular p ∧ 4 ≤ (TwoFocus.form p).cycles.encard :=
  Metric.mem_nhds_iff.mp family_lower

end
end FourCycles.Shi
