import SurgeActions261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Surge
open FourCycles (DoubleParams)
variable {p:DoubleParams} {q C:ℝ} {m:Plane} {r:Slice}
abbrev X (q:ℝ) (r:Slice):=path q r 1
abbrev Y (q:ℝ) (r:Slice):=path q r (K r)
abbrev D₁ (q C:ℝ) (r:Slice):=D q C r 1 (K r)
abbrev D₂ (q C:ℝ) (r:Slice):=D q C r (K r) 1
abbrev H₁ (q C:ℝ) (r:Slice):=H q C r 1
abbrev H₂ (q C:ℝ) (r:Slice):=H q C r (K r)
def gap (q C:ℝ) (r:Slice):=(-q*K r-(1-q))*a r-L q C*(K r-1)^2
namespace Area
variable (h:Area q C r)
include h
theorem ful₁:
    (D₁ q C r+4*Surge.k q r 1*a r)*(K r-1)=
     (1-(K r-1)*(1-q))*a r+(1-2*q+2*q/K r)*b r:=by
  have h₁:=h.k
  have h₂:=sub_pos.mpr h.zone
  have ha:1+q*2≠0:=by linarith only [h.lo]
  have hb:1+2*q≠0:=by linarith only [h.lo]
  unfold D₁ D J lam j e Surge.k τ lift clock
  field_simp;ring
theorem ful₂:
    (D₂ q C r+4*Surge.k q r (K r)*a r)*(K r-1)=
    -(K r-1)^2*L q C+(-(1-q)*K r^2+2*K r-q)*a r+((1-q)*K r+q)*b r:=by
  have h₂:=sub_pos.mpr h.zone
  have ha:1+q*2≠0:=by linarith only [h.lo]
  have hb:1+2*q≠0:=by linarith only [h.lo]
  unfold D₂ D J lam j e L Surge.k τ lift clock
  field_simp;ring
theorem bridge₁ (hb:b r=0):
    (D₁ q C r+(K r-1)*H₁ q C r)*(K r-1)= -gap q C r:=by
  have he:=h.ful₁
  unfold H₁ H gap
  rw [hb,sub_zero]
  rw [hb,mul_zero,add_zero] at he
  linear_combination he+(K r-1)*hold (N:=1) h+(K r-1)*a r*skip (N:=1) h
theorem bridge₂ (hb:b r=0):
    (D₂ q C r+(K r-1)*H₂ q C r)*(K r-1)=K r*a r*(1+2*q*(K r-1)):=by
  have he:=h.ful₂
  unfold H₂ H
  rw [hb,sub_zero]
  rw [hb,mul_zero,add_zero] at he
  linear_combination he+(K r-1)*hold (N:=K r) h+(K r-1)*a r*skip (N:=K r) h
end Area
end Chambers.Rock.Surge