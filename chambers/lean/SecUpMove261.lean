import SecDown261

/-! The radial deformation in an arbitrary direct
frame fixing the horizontal secant. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.SecPair.Up
open Chambers.Affine Wheel
variable (f : Coeff) (s t : ℝ)

def moved : Coeff := ![f 0,f 1-t,f 2,f 3+t,f 4-s,f 5,f 6,f 7,f 8-t,f 9,f 10+t,f 11-s]
def amp := f 1^2-f 7*(f 2+f 4)
def axis := (f 1+Real.sqrt (amp f))/f 7
def power (p : Plane) := f 7*p.1^2+(f 8-f 1)*p.1*p.2-f 2*p.2^2
def tangent (p : Plane) := f 1*p.1^2+(f 11-f 2-f 4)*p.1*p.2-f 5*p.2^2
def base (p : Plane) := amp f*p.1^2+(f 1*(f 11+f 2)-f 7*f 5-f 8*(f 2+f 4))*p.1*p.2
   +(f 2*f 11-f 8*f 5)*p.2^2
def gap (p : Plane) := base f p+s*power f p-t*tangent f p
def eig (q : ℝ) := f 7*q^2-2*f 1*q+(f 2+f 4)

theorem start : moved f 0 0=f := by ext i;fin_cases i <;> simp [moved]
theorem move_cont : Continuous (fun z : ℝ × ℝ => moved f z.1 z.2) := by
  apply continuous_pi;intro i;fin_cases i <;> simp [moved] <;> fun_prop

theorem vel_eq (p : Plane) : vel f p=vel (moved f s t) p+(t*(1-p.1)+s*p.2) • p := by
  ext <;> simp [vel,hom,moved] <;> ring
theorem mark : tr (moved f s t) 0=tr f 0-2*t := by simp [tr,moved];ring
theorem still : Resonant.clear (moved f s t)=Resonant.clear f := by simp [Resonant.clear,tr,det,moved];ring
theorem spin_eq (p : Plane) : spin (moved f s t) p=spin f p := by
  unfold spin;rw [vel_eq f s t];simp [wedge];ring
theorem ang_eq (p : Plane) : ang (moved f s t) p=ang f p := by simp [ang,hom,moved];ring
theorem initial_eq (p : Plane) : initial (moved f s t) p=power f p := by simp [power,initial,wedge,jac,act,moved];ring

variable {f}
structure Root (f : Coeff) extends Resonant f where
  sharp : 0<Resonant.clear f
  regular : 0<Angle.D f
  growing : 0<Angle.K f
namespace Root
variable (h : Root f)
include h

theorem origin : f 0=0 ∧ f 6=0 := by simpa [vel,hom] using h.sole.1
theorem knots : vel (moved f s t) 0=0 ∧ vel (moved f s t) (peg 1)=0 := by
  have hi := vel_eq f s t 0
  have hh := vel_eq f s t (peg 1)
  rw [h.sole.1] at hi
  rw [h.other] at hh
  exact ⟨by simpa using hi.symm,by simpa [peg] using hh.symm⟩

theorem power {p : Plane} (hp : p≠0) : 0<Up.power f p := by
  have hm : Node.Focus (jac f 0) := by rw [Node.Focus,trace_jac,determinant_jac];exact sub_pos.mp h.sharp
  have hh := pos_of_mul_pos_right (hm.sign hp) (show 0≤(jac f 0).1.2 by simpa [jac] using h.up.le)
  rw [←initial_eq f 0 0,start]
  exact hh

theorem rotor : Rotor (moved f s t) :=
  ⟨(h.knots ..).1,fun _ hp => (initial_eq ..).symm ▸ h.power hp⟩

theorem radial (p : Plane) :
    wedge (act (jac (moved f s t) 0) p) (hom (moved f s t) p 0)=p.2*gap f s t p := by
  obtain ⟨h₁,h₂,h₃⟩ := h.relations
  simp [gap,moved,jac,wedge,act,hom,h₁,h₂,h₃,base,Up.power,tangent,amp]
  ring

theorem tangent (p : Plane) : p.2*Up.tangent f p=p.1*Up.power f p+ang f p := by
  obtain ⟨h₁,h₂,h₃⟩ := h.relations
  simp [Up.power,Up.tangent,ang,hom,h₁,h₂,h₃];ring

theorem amp_pos : 0<amp f := by
  obtain ⟨h₁,h₂,h₃⟩ := h.relations
  have hh := h.sole.2.2 _ h.other (by simp [peg])
  simp [peg,det,h₁,h₂,h₃] at hh
  unfold amp;linarith only [hh]

theorem amp_eq : f 7*axis f=f 1+Real.sqrt (amp f) := mul_div_cancel₀ _ h.up.ne'
theorem axis_eq : eig f (axis f)=0 := by
  apply mul_left_cancel₀ h.up.ne'
  have hv := h.amp_eq
  have he := Real.sq_sqrt h.amp_pos.le
  unfold eig
  change Real.sqrt (amp f)^2=f 1^2-f 7*(f 2+f 4) at he
  linear_combination (f 7*axis f-f 1+Real.sqrt (amp f))*hv+he

theorem above {q : ℝ} (hq : axis f≤q) : 0≤eig f q := by
  have he := h.axis_eq
  have hb := h.amp_eq
  have hv := mul_le_mul_of_nonneg_left hq h.up.le
  have hk : 0≤f 7*(q+axis f)-2*f 1 := by linarith only [hb,hv,Real.sqrt_nonneg (amp f)]
  unfold eig at *
  linarith only [he,mul_nonneg hk (sub_nonneg.mpr hq)]

theorem axis_high : Angle.x f/2<axis f := by
  by_contra! hn
  have he := h.above hn
  have hk := h.growing
  change 0<Gauge.pace (Angle.x f) (Angle.u f) (jac f (peg 1)) at hk
  rw [h.pace] at hk
  have hd : (Angle.x f)^2<4*Angle.u f := Cardano.strict h.regular
  unfold eig at he
  linarith only [he,hk,mul_lt_mul_of_pos_left hd h.up]

theorem base_eq (z : ℝ) : 0<base f (z,1) := by
  have he := h.radial 0 0 (z,1)
  simp only [start,gap,zero_mul,sub_zero,add_zero,one_mul] at he
  rw [←he];exact h.toResonant.gap z

end Root
end Chambers.SecPair.Up
