import WindingLoop261
import WheelLinear261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {f g : Coeff} {d : ℝ} {K : Set Plane}

def bias (g : Coeff) (d : ℝ) : Coeff :=
  ![g 0,g 1+d,g 2,g 3,g 4,g 5,g 6,g 7,g 8+d,g 9,g 10,g 11]

theorem bias_zero (g : Coeff) : bias g 0=g := by
  ext i; fin_cases i <;> simp [bias]

theorem bias_cont (g : Coeff) : Continuous (bias g) := by
  apply continuous_pi
  intro i; fin_cases i <;> simp [bias] <;> fun_prop

theorem bias_vel (g : Coeff) (d : ℝ) (p : Plane) :
    vel (bias g d) p = vel g p + d • p := by
  ext <;> simp [bias,vel,hom] <;> ring

theorem bias_spin (g : Coeff) (d : ℝ) (p : Plane) : spin (bias g d) p=spin g p := by
  simp [spin,bias_vel,wedge]; ring

theorem bias_tr (g : Coeff) (d : ℝ) (p : Plane) : tr (bias g d) p = tr g p+2*d := by
  simp [tr,bias]; ring

theorem bias_add (g : Coeff) (a b : ℝ) : bias (bias g a) b = bias g (a+b) := by
  ext i; fin_cases i <;> simp [bias,add_assoc]

theorem Rotor.biased (h : Rotor g) (d : ℝ) : Rotor (bias g d) := by
  refine ⟨by simp [bias_vel,h.base],?_⟩
  intro p hp
  rw [show initial (bias g d) p = initial g p by simp [initial,wedge,act,jac,bias]; ring]
  exact h.rot p hp

theorem Face.biased (B : Face) (h : Rotor g) (d r a : ℝ) (ha : a ≠ 0) :
    B.angular (bias g d) a r=B.angular g a r ∧
    B.growth (bias g d) a r=B.growth g a r+d := by
  constructor
  · apply mul_left_cancel₀ (pow_ne_zero 2 ha)
    rw [←B.field_spin (h.biased d),←B.field_spin h,bias_spin]
  have he : vel (B.F (bias g d)) (a,a*r) = vel (B.F g) (a,a*r)+d • (a,a*r) := by
    rw [←B.point_frame,B.speed,B.speed,bias_vel]
    ext <;> simp [act] <;> ring
  rw [Polar.polar (B.base (h.biased d)),Polar.polar (B.base h)] at he
  have hv := congrArg Prod.fst he
  apply mul_left_cancel₀ ha
  simp at hv
  unfold Face.growth
  linear_combination hv

variable {z : ℝ → Space} {t : ℝ}

theorem Face.bias_deriv (B : Face) (h : Guard g K) (hz : Trajectory (bias g d) z)
    (ht : B.patch h z t) (he : affine (z t) ∈ rim K) :
    B.gap h z t=0 ∧ deriv (B.gap h z) t=(z t).2*B.X (affine (z t))*d := by
  have ha := (B.is_rim h ht.2.1).mp he
  have hu : B.gap h z t=0 := sub_eq_zero.mpr ha
  refine ⟨hu,?_⟩
  have hb := (B.gap_rate h (h.toRotor.biased d) hz ht).deriv
  let r := B.u (affine (z t))
  obtain ⟨hc,hd⟩ := B.biased h.toRotor d r (B.radius h r) (B.pos h r).ne'
  have hp := B.positive h.toRotor _ _ ht.2.2
  dsimp only [r] at hc hd
  rw [hb,hu,hc,hd,Face.slopeAt,div_mul_cancel₀ _ hp.ne',ha]
  ring

end Chambers.Wheel
