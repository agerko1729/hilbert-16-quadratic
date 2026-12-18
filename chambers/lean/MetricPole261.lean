import Screen261

/-! Compact angular and reciprocal distance in a homogeneous chart
based at an equilibrium. The factor in the signed polynomial
vanishes at infinity and restores the correct crossing sign there. -/
open Set Filter
noncomputable section
namespace Chambers.Polar
open Chambers.Affine

def invdist (G : Space → Plane) (q : Space) := q.2 / xval G q
def signed (g : Coeff) (r : ℝ) := -H g r * K g r * D g r
def speed (g : Coeff) (m r : ℝ) := H g r + m*K g r
def pull (g : Coeff) (m r : ℝ) := P g r + m*A g r

theorem smoothH (g : Coeff) : Differentiable ℝ (H g) := by unfold H Q P; fun_prop
theorem smoothK (g : Coeff) : Differentiable ℝ (K g) := by unfold K B A; fun_prop

theorem derivative (g : Coeff) (r : ℝ) : HasDerivAt (signed g)
    (-(deriv (H g) r*K g r + H g r*deriv (K g) r)*D g r - H g r*K g r*E g r) r := by
  exact (((smoothH g r).hasDerivAt.neg.mul (smoothK g r).hasDerivAt).mul
    (deriv_D g r)).congr_deriv (by simp; ring)

theorem speed_eq (g : Coeff) {m : ℝ} (hm : m ≠ 0) (r : ℝ) :
    speed g m r = m*rate g m⁻¹ r := by
  unfold speed rate
  field_simp
  ring

theorem stopped {g : Coeff} {m r : ℝ} (h : speed g m r = 0) :
    H g r = -(m*K g r) ∧ D g r = -K g r*pull g m r := by
  refine ⟨eq_neg_of_add_eq_zero_left h,?_⟩
  unfold speed pull D H K at *
  linear_combination A g r*h

theorem regular_speed {g : Coeff} {m r : ℝ} (hm : 0 < m) (hk : K g r ≠ 0)
    (hs : speed g m r = 0) : 0 < -H g r*K g r := by
  rw [(stopped hs).1]
  nlinarith only [mul_pos hm (sq_pos_of_ne_zero hk)]

theorem speed_index {g : Coeff} (hg : vel g 0 = 0) {m r : ℝ} (hm : 0 < m) (hk : K g r ≠ 0)
    (hu : speed g m r = 0) (h : signed g r = 0) :
    vel g (m⁻¹,m⁻¹*r) = 0 ∧ (det g (m⁻¹,m⁻¹*r) < 0 ↔ 0 < deriv (signed g) r) := by
  have hp := regular_speed hm hk hu
  have hd := (mul_eq_zero.mp h).resolve_left hp.ne'
  have hh := neg_ne_zero.mp (left_ne_zero_of_mul hp.ne')
  rw [speed_eq _ hm.ne'] at hu
  have he := zero_of_stopped hg hh hd ((mul_eq_zero.mp hu).resolve_left hm.ne')
  refine ⟨he,?_⟩
  rw [(zero_data hg (inv_ne_zero hm.ne') he).2.2,(derivative g r).deriv,hd]
  rw [show -(deriv (H g) r*K g r + H g r*deriv (K g) r)*0-H g r*K g r*E g r =
    (-H g r*K g r)*E g r by ring,mul_pos_iff_of_pos_left hp,neg_mul,neg_lt_zero,
    mul_pos_iff_of_pos_left (inv_pos.mpr hm)]

theorem angular_slope (g : Coeff) (x r : ℝ) : ang g (x,x*r) = x^3*H g r := by
  unfold ang hom H P Q
  ring

theorem boundary_index {g : Coeff} {x r : ℝ} (hh : H g r = 0) (hk : K g r ≠ 0)
    (hs : 0 < turn g (x,x*r)*radial g ((x,x*r),0)) :
    0 < deriv (signed g) r := by
  have hd : D g r = -K g r * P g r := by
    have he := (stopped (m:=0) (show speed g 0 r = 0 by simp [speed,hh])).2
    simpa [pull] using he
  have he : deriv (H g) r = g 10-g 3+2*(g 11-g 4)*r-3*g 5*r^2 := by
    have ha (a b c : ℝ) : HasDerivAt (fun r => a+b*r+c*r^2) (b+2*c*r) r := by
      exact ((((hasDerivAt_id r).const_mul b).const_add a).add
        (((hasDerivAt_id r).pow 2).const_mul c)).congr_deriv (by simp; ring)
    have hb : HasDerivAt (H g) (g 10-g 3+2*(g 11-g 4)*r-3*g 5*r^2) r :=
      ((ha (g 9) (g 10) (g 11)).sub
        ((hasDerivAt_id r).mul (ha (g 3) (g 4) (g 5)))).congr_deriv (by simp; ring)
    exact hb.deriv
  have ht : turn g (x,x*r) = x^3*(1+r^2)*deriv (H g) r := by
    rw [he]
    unfold H Q P at hh
    unfold turn
    linear_combination -3*x^3*r*hh
  have hr : radial g ((x,x*r),0) = x^3*(1+r^2)*P g r := by
    unfold H Q P at hh
    unfold radial hom P
    linear_combination x^3*r*hh
  rw [ht,hr] at hs
  have hv : 0 < deriv (H g) r * P g r := by
    by_contra! hn
    nlinarith only [hs,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (x^3*(1+r^2))) hn]
  rw [(derivative g r).deriv,hh,hd]
  nlinarith only [mul_pos (sq_pos_of_ne_zero hk) hv]

end Chambers.Polar