import SecResonance261

/-! Explicit motion of the angular double root.
The autonomous system on the wall admits the first integral
(d + K t) / sqrt(1 + t²), where K = a+2b-1. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.SecWeak
variable {a b h d r t : ℝ}

theorem Wall.cap (w : Wall a b h d r t) : 0<a+2*b-1-d*t := by
  have he : 3*D a b h (-t,1)=(1+t^2)*(a+2*b-1-d*t) := by
    simp only [D]
    rw [show h=d-r*t^2 by linarith only [w.value],w.sum,
      show a=1+b-t^2-2*r*t by linarith only [w.mid]]
    ring
  exact pos_of_mul_pos_right (he ▸ mul_pos (by norm_num) (w.gap.pos (by simp))) (by positivity)

namespace Contact

structure Motion where
  top : ℝ
  K : ℝ
  L : ℝ

def make (a b d t : ℝ) : Motion := ⟨t,a+2*b-1,(d+(a+2*b-1)*t)/Real.sqrt (1+t^2)⟩

namespace Motion
variable (m : Motion)

def T (s : ℝ) := m.top-s
def root (s : ℝ) := Real.sqrt (1+m.T s^2)
def D (s : ℝ) := m.L*m.root s-m.K*m.T s
def R (s : ℝ) := m.D s-2*m.T s
def B (s : ℝ) := (m.K+2*m.D s*m.T s-3*m.T s^2)/3
def A (s : ℝ) := 1+m.K-2*m.B s
def H (s : ℝ) := m.D s-m.R s*m.T s^2

def speed (s : ℝ) := m.K-m.L*(m.T s/m.root s)
def gain (s : ℝ) := (2*m.speed s*m.T s-2*m.D s+6*m.T s)/3
def push (s : ℝ) := m.speed s*(1+m.T s^2)-3*m.T s*m.gain s

theorem root_pos (s : ℝ) : 0<m.root s := Real.sqrt_pos.mpr (by positivity)
theorem root_sq (s : ℝ) : m.root s^2=1+m.T s^2 := Real.sq_sqrt (by positivity)
theorem speed_id (s : ℝ) : (1+m.T s^2)*m.speed s=m.K-m.D s*m.T s := by
  unfold speed D
  rw [←m.root_sq]
  field_simp [(m.root_pos s).ne']
  linear_combination m.K*(m.root_sq s)

theorem t_diff (s : ℝ) : HasDerivAt m.T (-1) s := by
  exact (hasDerivAt_id' s).const_sub _
theorem root_diff (s : ℝ) : HasDerivAt m.root (-(m.T s/m.root s)) s := by
  have he := (((m.t_diff s).pow 2).const_add 1).sqrt (by change 1+m.T s^2 ≠ 0;positivity)
  apply he.congr_deriv
  dsimp [root];ring
theorem d_diff (s : ℝ) : HasDerivAt m.D (m.speed s) s := by
  apply (((m.root_diff s).const_mul m.L).sub ((m.t_diff s).const_mul m.K)).congr_deriv
  unfold speed;ring
theorem r_diff (s : ℝ) : HasDerivAt m.R (m.speed s+2) s := by
  apply ((m.d_diff s).sub ((m.t_diff s).const_mul 2)).congr_deriv
  ring
theorem b_diff (s : ℝ) : HasDerivAt m.B (m.gain s) s := by
  have h₁ := ((((m.d_diff s).const_mul 2).mul (m.t_diff s)).const_add m.K)
  apply ((h₁.sub (((m.t_diff s).pow 2).const_mul 3)).div_const 3).congr_deriv
  dsimp [gain];ring
theorem a_diff (s : ℝ) : HasDerivAt m.A (-2*m.gain s) s := by
  apply (((m.b_diff s).const_mul 2).const_sub (1+m.K)).congr_deriv
  ring
theorem h_diff (s : ℝ) : HasDerivAt m.H (m.push s) s := by
  apply ((m.d_diff s).sub ((m.r_diff s).mul ((m.t_diff s).pow 2))).congr_deriv
  dsimp [push,gain,R];ring

theorem invariants (s : ℝ) :
    m.D s=m.R s+2*m.T s ∧ 1+m.B s-m.A s=m.T s^2+2*m.R s*m.T s ∧
    m.H s-m.D s= -m.R s*m.T s^2 := by
  unfold H R A B;constructor
  · ring
  constructor <;> ring

end Motion
end Contact
end Chambers.SecWeak
