import Cuts261

/-! The slope and the radial velocity on rays based at an equilibrium. -/
open Set Filter
noncomputable section
namespace Chambers.Polar
open Chambers.Affine
variable (g : Coeff)

def A (r : ℝ) := g 1+g 2*r
def B (r : ℝ) := g 7+g 8*r
def P (r : ℝ) := g 3+g 4*r+g 5*r^2
def Q (r : ℝ) := g 9+g 10*r+g 11*r^2
def K (r : ℝ) := B g r - r*A g r
def H (r : ℝ) := Q g r - r*P g r
def D (r : ℝ) := A g r * Q g r - B g r * P g r
def E (r : ℝ) := g 2 * Q g r + A g r * (g 10+2*g 11*r)
  - g 8 * P g r - B g r * (g 4+2*g 5*r)
def rate (x r : ℝ) := K g r + x*H g r

theorem deriv_D (r : ℝ) : HasDerivAt (D g) (E g r) r := by
  have h (a b : ℝ) : HasDerivAt (fun r => a+b*r) b r := by
    simpa using ((hasDerivAt_id r).const_mul b).const_add a
  have k (a b c : ℝ) : HasDerivAt (fun r => a+b*r+c*r^2) (b+2*c*r) r := by
    exact ((h a b).add (((hasDerivAt_id r).pow 2).const_mul c)).congr_deriv (by simp; ring)
  exact (((h (g 1) (g 2)).mul (k (g 9) (g 10) (g 11))).sub
    ((h (g 7) (g 8)).mul (k (g 3) (g 4) (g 5)))).congr_deriv (by unfold E A B P Q; ring)

theorem identity (x r : ℝ) :
    (A g r+x*P g r)*H g r = D g r + rate g x r*P g r := by
  unfold rate D K H
  ring

variable {g} (hg : vel g 0 = 0)
include hg

theorem polar (x r : ℝ) :
    vel g (x,x*r) = (x*(A g r+x*P g r), x*(B g r+x*Q g r)) := by
  obtain ⟨ha,hb⟩ := Network.Chart.constants hg
  ext <;> simp [vel,hom,A,B,P,Q,ha,hb] <;> ring

theorem wedge_rate (x r : ℝ) :
    wedge (1,r) (vel g (x,x*r)) = x*rate g x r := by
  rw [polar hg]
  unfold wedge rate K H
  ring

theorem inactive (r : ℝ) (ha : K g r = 0) (hb : H g r = 0) (t : ℝ) :
    wedge (1,r) (vel g (0+t • ((1,r):Plane))) = 0 := by
  have he : 0+t • ((1,r):Plane) = (t,t*r) := by simp
  rw [he,wedge_rate hg]
  simp [rate,ha,hb]

theorem zero_of_stopped {x r : ℝ} (hh : H g r ≠ 0)
    (hd : D g r = 0) (hk : rate g x r = 0) : vel g (x,x*r) = 0 := by
  have ha := identity g x r
  rw [hd,hk,zero_mul,add_zero] at ha
  have ha' := (mul_eq_zero.mp ha).resolve_right hh
  have hb' : B g r+x*Q g r = 0 := by
    unfold rate K H at hk
    linear_combination hk+r*ha'
  simp [polar hg,ha',hb']

theorem zero_data {x r : ℝ} (hx : x ≠ 0) (hv : vel g (x,x*r) = 0) :
    rate g x r = 0 ∧ D g r = 0 ∧ det g (x,x*r) = -x*E g r := by
  rw [polar hg] at hv
  have ha := (mul_eq_zero.mp (congrArg Prod.fst hv)).resolve_left hx
  have hb := (mul_eq_zero.mp (congrArg Prod.snd hv)).resolve_left hx
  refine ⟨?_,?_,?_⟩
  · unfold rate K H
    linear_combination hb-r*ha
  · unfold D
    linear_combination Q g r * ha - P g r * hb
  unfold det E A B P Q at *
  linear_combination (g 8+2*x*(g 10+2*g 11*r))*ha - (g 2+2*x*(g 4+2*g 5*r))*hb

end Chambers.Polar