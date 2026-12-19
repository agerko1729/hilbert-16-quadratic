import JettyChart261
import BeaconShift261
import BeaconChord261
import BeaconBreeze261

open Set Filter Function MeasureTheory FourCycles
open ChamberPressure ChamberLoopBarrier ChamberNegativeRank
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Beacon
open ChamberNegativeAction (Range)
variable {f g:Branch} {p:Params} {q y x l u A h e s t:ℝ} {w:ℝ→ℝ}
open Ascend Ascend.Basin
variable {Z D:ℝ}
theorem four (h:Area p) (hq:p.q<0):4<p.A:=by
  have ht:=h.strength
  unfold Focused.strength at ht
  linarith only [ht,mul_neg_of_neg_of_pos hq (add_pos zero_lt_one h.pos)]
def rate (q D:ℝ):=(1+D)*(1-q)/(-q)
theorem scale (h:Area p) (hq:p.q<0) (hD:p.A≤D):
    p.β+p.α≤rate p.q D*p.θ:=by
  have hp:=add_pos zero_lt_one h.pos
  have hk:=h.k_pos
  have ht:p.p<1:=(div_lt_one hp).mpr (by linarith)
  have hf:p.f p.p=(p.k-p.p)/((1+p.A)*p.k):=by
    change (1-p.A/(1+p.A))*(p.k-p.p)/p.k=(p.k-p.p)/((1+p.A)*p.k)
    field_simp;ring
  have hh:=h.least hq
  rw [hf,←mul_div_assoc,div_le_iff₀ (mul_pos hp hk)] at hh
  have hx:-p.q≤p.k-p.p:=by unfold Params.k;linarith
  have ha:0≤p.β+p.α:=add_nonneg (h.theta.trans h.back).le h.alpha
  unfold rate;rw [div_mul_eq_mul_div,le_div_iff₀ (neg_pos.mpr hq)]
  change (p.β+p.α)*(-p.q)≤(1+D)*p.k*p.θ
  linarith only [mul_le_mul_of_nonneg_left hx ha,hh,mul_le_mul_of_nonneg_left hD (mul_pos hk h.theta).le]
theorem positiveC (h:Area p) (hq:p.q<0):0<p.C:=by
  have hz:=Jetty.Dock.lower_pos (by linarith only [h.low]) hq
  linarith only [hz,Jetty.Dock.theta_eq p,h.theta]
theorem rate_pos (hq:q<0) (hD:0<D):0<rate q D:=by
  unfold rate;have :=neg_pos.mpr hq;have :0<1-q:=by linarith
  positivity
abbrev Data4:=ℝ×Base
def rake (q:ℝ) (u:Data4):Patch:=
  let R:=(1+q)*((1+2*q)⁻¹)^2
  let e:=(u.1+R)*(1-u.2.1)-u.2.2.1-u.2.2.2
  ((q,u.1),u.2.1,e,R-u.2.1*(u.1*u.2.1+e)-(1+u.2.1)*u.2.2.2)
def cage (q D Z:ℝ):Set Patch:=rake q '' (Icc 0 (Z+Jetty.Dock.baseC q) ×ˢ (Icc 4 D ×ˢ
  (Icc 0 (rate q D*Z) ×ˢ Icc 0 (rate q D*Z))))
theorem cage_compact:IsCompact (cage q D Z):=
  (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).image (by unfold rake;fun_prop)
theorem cage_in (h:Area p) (hq:p.q<0) (hD:p.A≤D) (hZ:p.θ≤Z):code p∈cage p.q D Z:=by
  have hi:=four h hq
  have hk:0<p.β:=h.theta.trans h.back
  have hs:=(scale h hq hD).trans (mul_le_mul_of_nonneg_left hZ (rate_pos hq (h.pos.trans_le hD)).le)
  refine ⟨(p.C,p.A,p.β,p.α),⟨⟨(positiveC h hq).le,by exact sub_le_iff_le_add.mp ((Jetty.Dock.theta_eq p) ▸ hZ)⟩,
    ⟨hi.le,hD⟩,⟨hk.le,?_⟩,h.alpha,?_⟩,?_⟩
  · exact (le_add_of_nonneg_right h.alpha).trans hs
  · exact (le_add_of_nonneg_left hk.le).trans hs
  have he:=p.interpolate_e h.pos h.bank.ne'
  have hj:=from_area h
  simp only [fill,base,Prod.mk.injEq,true_and,Ascend.ceiling] at hj
  unfold Params.t at he hj
  simp only [rake,code,base,←he,hj]

theorem cage_base {v:Patch} (hv:v∈cage q D Z):v.1.1=q ∧ 4≤v.2.1:=by
  obtain ⟨z,h,rfl⟩:=hv
  exact ⟨rfl,h.2.1.1⟩

end Chambers.Rock.Beacon
