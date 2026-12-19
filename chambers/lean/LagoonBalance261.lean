import LagoonPower261

/-! A Lyapunov primitive in the well with an invariant
    saddle secant. The fractional power is integrable there. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
open Lagoon (power power_cont power_incr power_d)
open Chambers.Sct.Inlet.Hit (Y Q)
variable (a:Sheet)
def ex:=1-a.knotRate
def coeffN:=a.ex/(1+a.ex)
def valueX (x:ℝ):=(1-a.u*x)*(1-a.v*x)
def gradX (x:ℝ):=2*a.u*a.v*x-a.u-a.v
def nullX (x:ℝ):= -a.valueX x/x
def weightX (x:ℝ):=Real.exp (-a.knotGain*x)
def densityX (x:ℝ):=a.knotGain*a.weightX x*(Real.exp x-1)^2*power a.ex (a.nullX (Real.exp x))
def integralX (x:ℝ):=∫ s in 0..x,a.densityX s
def formX (p:Plane):=a.weightX (Real.log (Y p))*power a.ex (a.wall p)*(a.coeffN*Y p*a.wall p+a.valueX (Y p))
def totalX (p:Plane):= -a.formX p-a.integralX (Real.log (Y p))
def riseX (p:Plane):=(a.knotGain*a.weightX (Real.log (Y p))*(Y p-1)^2/Y p)*
    ((power a.ex (a.wall p)-power a.ex (a.nullX (Y p)))*Q p)
structure Straight (a:Sheet):Prop where
  valid:a.Valid
  inner:a.Inner
  cut:a.σ 0=0
theorem Qwet (p:Plane):Q p=Y p*a.wall p+a.valueX (Y p):=(a.transverse 0 p).symm.trans (a.wet ..)
theorem dvalueX (x:ℝ):HasDerivAt a.valueX (a.gradX x) x:=by
  refine ((((hasDerivAt_id' x).const_mul a.u).const_sub 1).fun_mul (((hasDerivAt_id' x).const_mul a.v).const_sub 1)).congr_deriv ?_
  unfold gradX;ring
variable {a}
namespace Straight
variable (h:a.Straight)
include h
theorem frame:a.Frame:=⟨h.valid.1,h.inner,h.cut.ge⟩
theorem negative:a.sign<0:=lt_of_not_ge fun he=>
  (h.inner.index h.cut.le).not_gt (h.frame.flare (h.inner.2.2.trans h.valid.sorted.2.1) he).2
theorem ex_pos:0<a.ex:=by
  have hv:=a.kres h.valid h.inner
  rw [a.offset_val] at hv
  have hp:=mul_pos h.valid.1.1 (sub_pos.mpr (h.inner.2.2.trans h.valid.sorted.2.1))
  apply pos_of_mul_pos_left _ hp.le
  unfold ex;linarith only [hv,h.frame.offset_neg]
theorem gain_pos:0<a.knotGain:=a.kgain h.valid h.inner
theorem divX (p:Plane):tr (a.F 0) p=a.drift p+(1+a.q)*a.wall p+a.gradX (Y p):=by
  have hh:=h.cut
  simp [tr,F,drift,wall,gradX,Y,σ,B] at *
  linear_combination (1+p.2)*hh
theorem zeroX (hy:Y p≠0):
    a.ex*a.drift p+(1-a.knotGain)*a.coeffN*a.wall p+a.gradX (Y p)-a.knotGain*a.valueX (Y p)/Y p=
    -a.knotGain*(Y p-1)^2/Y p:=by
  have hh:=a.rate_eq h.valid h.inner hy
  rw [h.divX,a.Qwet] at hh
  have hv:1+a.ex≠0:=(add_pos one_pos h.ex_pos).ne'
  have he:(1-a.knotGain)*a.coeffN= -a.ex*a.q:=by
    unfold coeffN;field_simp;unfold ex knotGain P;ring
  rw [he]
  field_simp at hh ⊢
  unfold ex knotGain P Y at *
  linear_combination -hh
theorem dIntegralX (x:ℝ):HasDerivAt a.integralX (a.densityX x) x:=by
  have hc:Continuous a.densityX:=by
    have :=power_cont h.ex_pos
    unfold densityX weightX nullX valueX;fun_prop (disch:=exact Real.exp_ne_zero)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
theorem contX (hp:0<Y p):ContinuousAt a.totalX p:=by
  have hn:1+p.2≠0:=hp.ne'
  have :=power_cont h.ex_pos
  have :Continuous a.integralX:=continuous_iff_continuousAt.mpr fun s=>(h.dIntegralX s).continuousAt
  unfold totalX formX weightX valueX Y wall;fun_prop
theorem upward (hp:0<Y p) (hy:p.2≠0) (hq:Q p≠0):0<a.riseX p:=by
  have he:Y p-1=p.2:=by simp [Y]
  have hv:(a.wall p-a.nullX (Y p))*Y p=Q p:=by rw [a.Qwet,nullX];field_simp;ring
  have hk:=power_incr h.ex_pos
  rw [riseX,he]
  refine mul_pos (div_pos (mul_pos (mul_pos h.gain_pos (Real.exp_pos _)) (sq_pos_of_ne_zero hy)) hp) ?_
  rcases lt_or_gt_of_ne hq with hq|hq
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr (hk (sub_neg.mp (neg_of_mul_neg_left (hv.trans_lt hq) hp.le)))) hq
  exact mul_pos (sub_pos.mpr (hk (sub_pos.mp (pos_of_mul_pos_left (hq.trans_eq hv.symm) hp.le)))) hq
end Straight
end Sheet
end Chambers.Sct.Inlet
