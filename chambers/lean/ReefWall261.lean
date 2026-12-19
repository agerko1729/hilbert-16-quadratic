import ReefMap261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Reef
open Offset (Raw)
variable {q B C d τ:ℝ}
variable {z:Space}
open FourCycles.Focus.General (mode Quad slice D4_formula D6_slice phase)
abbrev S (z:Space):=height (axis z)
def weight (z:Space):=1/Real.sqrt (S z)
def slope (z:Space):=T z/V z
def v₁ (z:Space):=2*Q z-1-V z
def v₂ (z:Space):=(slope z-3)*weight z
abbrev Home (z:Space):=Ready (axis z)
namespace Home
variable (h:Home z)
include h
theorem branch:V z≠0:=by simpa only [up] using h.nz
theorem speed:0<T z:=h.t
theorem time:slope z*V z=T z:=div_mul_cancel₀ _ h.branch
theorem balance:S z*(1-Q z)*(V z)^2+2*V z-1-Q z=W z:=by
  have hz:=div_mul_cancel₀ (size (axis z)) h.factor.ne'
  change S z*((1-Q z)*(u (axis z))^2)=W z+1+Q z-2*u (axis z) at hz
  rw [up] at hz
  linarith only [hz]
theorem zeroth:Hopf.first (G (axis z)) mark=0:=by
  rw [h.offset rfl];simp [axis]
theorem form:mode (field (G (axis z))) mark=slice (v₁ z) (v₂ z) (V z) (weight z) (slope z):=by
  have he:(rise (axis z)+bend (axis z)+Q z-1)/S z=V z-Q z:=by
    have ht:=h.numerator
    change Q z+_ = u (axis z)-W z*0/size (axis z) at ht
    rw [up,mul_zero,zero_div,sub_zero] at ht
    exact eq_sub_of_add_eq' ht
  have hu:bend (axis z)=slope z-T z:=by unfold bend;rw [up];rfl
  change mode (field (fieldAt (Q z) (bend (axis z)) (rise (axis z)) (S z) 0)) mark=_
  rw [core h.large,oscillator,he,hu]
  have hv: (v₁ z+(1+slope z)*V z)/4=Q z:=by unfold v₁;have hh:=h.time;unfold T at hh;linarith only [hh]
  have hb: (-v₂ z+(1+slope z)*weight z)/4=weight z:=by unfold v₂;ring
  simp only [slice,hv,hb,h.time,T]
  unfold weight S
  congr 1 <;> ring
theorem angle:phase (v₁ z) (v₂ z) (V z) (weight z)=4*W z/(S z*Real.sqrt (S z)):=by
  have hh:=h.balance
  have ha:=h.large
  have hb:=Real.sqrt_pos.mpr ha
  have hc:=h.branch
  unfold phase v₁ v₂ weight slope T
  rw [←hh]
  generalize he:Real.sqrt (S z)=w at *
  have hk:w^2=S z:=he ▸ Real.sq_sqrt ha.le
  rw [←hk]
  field_simp;ring
theorem second:Hopf.second (G (axis z)) mark=T z*(5*V z-T z)*W z/(48*(V z)^2*S z*Real.sqrt (S z)):=by
  rw [Hopf.second,h.form,D6_slice,h.angle]
  have ha:=h.large
  have hb:=h.branch
  unfold slope;field_simp;ring
end Home
end Chambers.Rock.Reef