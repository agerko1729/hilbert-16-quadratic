import QuayPeak261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Quay
open FourCycles Confinement One.Stable
open Ascend Ascend.Basin
open Bautin (model)
open Ascend.Basin.Vale (Pin echo)
variable {p:Params} {m:Plane} {x y s t l r L I J:ℝ} {a:Patch→Plane} {u v d:Patch} {f:Coeff}
def scaled (p:Params) (t:ℝ):=2*p.C*t^4+p.e*t^3-c₁ p*t-2*c₂ p
def critical (p:Params) (t:ℝ):=8*p.C*t^3+3*p.e*t^2-c₁ p
theorem scales (ht:t≠0):scaled p t=t^3*slope p t:=by
  unfold scaled Confinement.slope;field_simp
theorem support (h:Area p) (hq:p.q<0) (hx:0<x) (hy:0<y):
    (y^3-x^3)*critical p x ≤ 3*x^2*(scaled p y-scaled p x):=by
  have hC:=h.negative_C hq
  have he:=h.c_pos
  have hr:3*x^2*(scaled p y-scaled p x)-(y^3-x^3)*critical p x=
      (y-x)^2*(2*p.C*x^2*(3*y^2+2*x*y+x^2)+c₁ p*(y+2*x)):=by
    unfold scaled critical;ring
  rw [←sub_nonneg,hr]
  positivity
theorem valley (h:Area p) (hq:p.q<0) (hx:0<x) (hs:slope p x<0) (ht:t∈Icc x p.A):slope p t<0:=by
  have hp:=hx.trans_le ht.1
  have ha:scaled p t<0:=by
    rcases le_total 0 (critical p t) with hc|hc
    · have he:=support h hq hp h.pos
      have hy:0≤(p.A^3-t^3)*critical p t:=
        mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hp.le ht.2 3)) hc
      have hh:=nonneg_of_mul_nonneg_right (hy.trans he) (show 0<3*t^2 by positivity)
      rw [scales h.pos.ne'] at hh
      exact (sub_nonneg.mp hh).trans_lt (mul_neg_of_pos_of_neg (pow_pos h.pos 3) h.end_slope)
    have he:=support h hq hp hx
    have hy:0≤(x^3-t^3)*critical p t:=
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hx.le ht.1 3)) hc
    have hh:=nonneg_of_mul_nonneg_right (hy.trans he) (show 0<3*t^2 by positivity)
    rw [scales hx.ne'] at hh
    exact (sub_nonneg.mp hh).trans_lt (mul_neg_of_pos_of_neg (pow_pos hx 3) hs)
  rw [scales hp.ne'] at ha
  exact neg_of_mul_neg_right ha (pow_nonneg hp.le _)

theorem seeks (h:Area p) (hq:p.q<0) (hx:0<x) (hh:x≤p.A) (hs:slope p x<0) (he:0≤p.R x):
    ∃m,Trident.Sound p m ∧ p.field.trace m≤0:=by
  have hc:ContinuousOn p.R (Icc x p.A):=fun _ ht=>
    (slope_deriv p (hx.trans_le ht.1).ne').continuousAt.continuousWithinAt
  obtain ⟨y,hy,hr⟩:=intermediate_value_Icc' hh hc ⟨h.R_A,he⟩
  have hp:=hx.trans_le hy.1
  let n:Plane:=(p.xNull y,y)
  have hv:p.field.eval n=0:=by rw [show n=(p.xNull y,y) from rfl,p.field_nullcline hp.ne',hr];rfl
  have hd:0<p.field.det n:=by
    rw [(axis_zero h hv).2.2.2.1]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos hp) (valley h hq hx hs hy)
  exact ⟨n,⟨h,hq,hv,hd,hp⟩,le_of_not_gt fun ht=>hy.2.not_gt ((Crest.up_trace h hv hp).mp ht)⟩
end Chambers.Quay
