import AscendValeShift261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Vale
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Motion
variable {p : Params} {m : Plane} {s r : ℝ}

open Shelf (grade red)
open ChamberWeakBound (X)
variable {d : Base}
theorem red_D (p : Params) (d : Base) : HasDerivAt (fun s => red (move p d s) (move p d s).A (move p d s).e)
    (-(p.C+(1+p.q)*p.t^2)*d.1-d.2.1) 0 := by
  apply ((((travel_A p d).const_sub 1).const_mul (p.C+(1+p.q)*p.t^2)).fun_sub (travel_E p d)).congr_deriv
  ring

theorem grade_D (h : Mark p) {i : ℝ} (hi : 0 ≤ i) :
    HasDerivAt (fun s => grade (move p (wind p i) s)) (surge p i) 0 := by
  let d := wind p i
  have h₁ := travel_A p d
  have h₂ := red_D p d
  rw [drift_eq h hi] at h₂
  have he := ((((h₁.const_mul p.q).sub_const p.k).fun_mul h₂).fun_add
    ((((h₁.const_add 1).pow 2).const_mul p.k).mul_const p.θ))
  apply he.congr_deriv
  simp only [stay,exchange h]
  rw [←surge_eq h hi]
  unfold qsign d;ring

def shrink (p : Params) (i : ℝ) := -2*p.β*(1-i)*press p i/(X p)^3
theorem tag_D (h : Mark p) {i : ℝ} (hi : 0 ≤ i) :
    HasDerivAt (fun s => tag (move p (wind p i) s)) (shrink p i) 0 := by
  let d := wind p i
  have h₁ := travel_A p d
  have h₂ := red_D p d
  rw [drift_eq h hi] at h₂
  have h₃ : HasDerivAt (fun s => X (move p d s)) (p.k*d.1) 0 := ((h₁.const_mul p.k).sub_const 1).sub_const p.q
  have hn : X (move p d 0)^3≠0 := by rw [stay];exact pow_ne_zero _ (X_pos h.toArea).ne'
  apply ((((h₂.pow 2).fun_mul (h₁.const_add 1)).fun_div (h₃.pow 3) hn)).congr_deriv
  simp only [Pi.pow_apply,stay,exchange h,shrink,drift,d,wind_A]
  have hv := X_pos h.toArea
  have ha := h.toArea.pos
  field_simp
  unfold X Params.k;ring

end Chambers.Ascend.Basin.Vale
