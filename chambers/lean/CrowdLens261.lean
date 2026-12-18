import CrowdInverse261

/-! Normalized height and transverse velocity. The
horizontal restoring term now has universal linear form. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
variable {w u : Binest.Data} {p : Plane} {v t : ℝ}

def normH (w : Binest.Data) := profile w w.X
def theta (w : Binest.Data) (v : ℝ) := profile w v/normH w
def axial (w : Binest.Data) (v : ℝ) := v/(normH w*power w v)
def rhythm (w : Binest.Data) (v : ℝ) := steep w v*power w v
def damp (w : Binest.Data) (v : ℝ) := H w v/rhythm w v
def lens (w : Binest.Data) (p : Plane) : Plane := (axial w p.2⁻¹*raised p,-theta w p.2⁻¹)
def see (w : Binest.Data) (p : Plane) := inverse w (-p.2*normH w)
def state (w : Binest.Data) (p : Plane) : Plane := (p.1/axial w (see w p)-see w p,(see w p)⁻¹)
def swing (z : Plane) (L h : ℝ) : Plane := (h*z.1-2*L*z.2,L*z.1)
def swingSet : Set Plane := {p | -1<p.2}

theorem power_d (w : Binest.Data) (hv : 0<v) :
    HasDerivAt (power w) ((1-w.q)*power w v/v) v := by
  have hh := (hasDerivAt_id' v).rpow_const (p:=1-w.q) (.inl hv.ne')
  rw [Real.rpow_sub_one hv.ne'] at hh
  exact hh.congr_deriv (by unfold power;ring)

namespace Roots
variable (h : Roots w)
include h
theorem factor : 0<normH w := h.bound
theorem axial_pos (hv : 0<v) : 0<axial w v := div_pos hv (mul_pos h.factor (power_pos w hv))
theorem rate_pos (hv : v∈Ioo 0 w.X) : 0<rhythm w v := mul_pos (h.steep_pos hv) (power_pos w hv.1)
theorem axial_d (hv : 0<v) : HasDerivAt (axial w) (w.q*axial w v/v) v := by
  have hp := (power_pos w hv).ne'
  have ha := h.factor.ne'
  refine ((hasDerivAt_id' v).fun_div ((power_d w hv).const_mul (normH w)) (mul_ne_zero ha hp)).congr_deriv ?_
  unfold axial;field_simp;ring
theorem theta_d (hv : v∈Ioo 0 w.X) : HasDerivAt (theta w) (steep w v/normH w) v :=
  (h.profile_d hv).div_const _
theorem rhythm_cont (hv : v∈Ioo 0 w.X) : ContinuousAt (rhythm w) v :=
  (h.steep_cont hv).mul (power_cont _ hv.1)
theorem unit (hv : v∈Ioo 0 w.X) : theta w v<1 := (div_lt_one h.factor).mpr (h.short hv)
theorem see_dom (hp : p∈swingSet) : -p.2*normH w<profile w w.X :=
  mul_lt_of_lt_one_left h.factor (by change -1<p.2 at hp;linarith only [hp])
theorem see_mem (hp : p∈swingSet) : see w p∈Ioo 0 w.X := (h.inverse_spec (h.see_dom hp)).1
theorem see_theta (hp : p∈swingSet) : theta w (see w p)= -p.2 := by
  unfold theta see;rw [(h.inverse_spec (h.see_dom hp)).2,mul_div_cancel_right₀ _ h.factor.ne']
theorem lens_mem (hp : p∈J w) : lens w p∈swingSet := neg_lt_neg (h.unit (h.interval hp))
theorem state_mem (hp : p∈swingSet) : state w p∈J w := by
  have hv := h.see_mem hp
  rw [h.belt,saddle_height]
  exact (inv_lt_inv₀ h.X hv.1).mpr hv.2
theorem see_lens (hp : p∈J w) : see w (lens w p)=p.2⁻¹ := by
  simp [see,lens,theta,h.factor.ne',h.inverse_at (h.interval hp)]
theorem state_lens (hp : p∈J w) : state w (lens w p)=p := by
  unfold state;rw [h.see_lens hp]
  ext <;> simp [lens,raised,(h.axial_pos (h.interval hp).1).ne']
theorem lens_state (hp : p∈swingSet) : lens w (state w p)=p := by
  ext <;> simp [lens,state,raised,h.see_theta hp,mul_div_cancel₀ _ (h.axial_pos (h.see_mem hp).1).ne']
theorem lens_base : lens w w.a=0 := by simp [lens,raised,Binest.Data.a,Chart.pt,theta]
theorem state_base : state w 0=w.a := by rw [←h.lens_base,h.state_lens (h.belt.mpr h.above)]
theorem lens_cont (hp : p∈J w) : ContinuousAt (lens w) p := by
  have hv := h.interval hp
  have hy : ContinuousAt (fun p : Plane=>p.2⁻¹) p := continuousAt_snd.inv₀ (h.high hp).ne'
  exact (((h.axial_d hv.1).continuousAt.comp (f:=fun p:Plane=>p.2⁻¹) hy).mul (continuousAt_fst.add hy)).prodMk
    ((h.theta_d hv).continuousAt.comp (f:=fun p:Plane=>p.2⁻¹) hy).neg
theorem state_cont (hp : p∈swingSet) : ContinuousAt (state w) p := by
  have hv := h.see_mem hp
  have hy : ContinuousAt (see w) p := (h.inverse_cont (h.see_dom hp)).comp
    (f:=fun p:Plane=> -p.2*normH w) (continuousAt_snd.neg.mul continuousAt_const)
  exact ((continuousAt_fst.div ((h.axial_d hv.1).continuousAt.comp hy) (h.axial_pos hv.1).ne').sub hy).prodMk
    (hy.inv₀ hv.1.ne')
theorem axial_eq (hv : v∈Ioo 0 w.X) :
    axial w v*R w v=2*rhythm w v*theta w v ∧ rhythm w v*axial w v=v*steep w v/normH w := by
  have hh := join_R w hv.1
  rw [←h.balance hv] at hh
  have ha := (power_pos w hv.1).ne'
  have hn := h.factor.ne'
  unfold axial theta rhythm
  constructor
  · field_simp;linear_combination hh
  field_simp
end Roots
end Chambers.Fence.Crowd
