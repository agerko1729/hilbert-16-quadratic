import WakeSun261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Wake
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {w:Site→Plane} {x y z:ℝ} {c:Knot v}

open Inlet (Sheet)
variable {a:Sheet} {p:Params}

open Keel (valueS)
open ChamberTimeIntegral (Column)
variable {X:Column}
def val (q A:ℝ):=(1-q-q*A)/((1-q)*(1+A)^2)
theorem eq_val (ha:0<p.A) (hq:p.q<1):p.f p.p=val p.q p.A:=by
  have hk:=sub_pos.mpr hq
  unfold Params.f Params.p Params.k val
  field_simp;ring
def slope (q A:ℝ):=(q*A+q-2)/((1-q)*(1+A)^3)
theorem dval (ha:0<x) (hq:y<1):HasDerivAt (val y) (slope y x) x:=by
  have hk:=sub_pos.mpr hq
  have i:=hasDerivAt_id' x
  have hf:=(i.const_mul y).const_sub (1-y)
  have hg:=((i.const_add 1).fun_pow 2).const_mul (1-y)
  refine (hf.fun_div hg (by positivity)).congr_deriv ?_
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
  unfold slope;field_simp;ring
theorem driftS (h:Water v) (X:Column) (hx:Fade.tangent (decode v) X):
    fderiv ℝ valueS v (vector X)=(decode v).θ*(X.e+Fade.M (decode v)*X.A)/(decode v).β^2-slope v.1.1 v.2.1*X.A:=by
  let p:=decode v
  let b:=X.e+Fade.M p*X.A
  have hp:p.indefinite:=h.high.mode
  have hb:0<p.β:=h.back
  have he:p.e=Fade.M p*(1-p.A)-p.β:=by
    rw [p.interpolate_e hp.1 (Form.high hp).ne',show p.α=0 from h.weak,sub_zero];rfl
  let g(t:ℝ):=decode (Fade.slide X (v,t))
  have ha:∀ᶠ t in 𝓝 (0:ℝ),0<(g t).A:=by
    exact (Fade.derivative hx).continuousAt.snd.fst.eventually_const_lt (by dsimp only;rw [Fade.begin];exact hp.1)
  have hc: (fun t=>valueS (Fade.slide X (v,t)))=ᶠ[𝓝 (0:ℝ)] (fun t=>p.θ/(p.β-t*b)-val p.q (p.A+t*X.A)):=by
    filter_upwards [ha] with t ht
    have hq: (g t).q=p.q:=rfl
    have hz: (g t).α=0:=by rw [show (g t).α=_ from Fade.alpha (X:=X) hp.2.2.1 hp.1 ht,h.weak,zero_mul]
    have hu: (g t).β=p.β-t*b:=by
      have hh: (g t).e=Fade.M p*(1-(g t).A)-(g t).β:=by
        rw [Params.interpolate_e _ ht (Form.high hp).ne',hz,sub_zero];rfl
      change p.e+t*X.e=Fade.M p*(1-(p.A+t*X.A))-(g t).β at hh
      unfold b;linarith only [hh,he]
    change (g t).θ/(g t).β-(g t).f (g t).p=_
    rw [eq_val ht (hq.trans_lt hp.2.2.2),hu]
    rfl
  have hi:=hasDerivAt_id' (0:ℝ)
  have h₁:HasDerivAt (fun t:ℝ=>p.θ/(p.β-t*b)) (p.θ*b/p.β^2) 0:=by
    simpa using (hasDerivAt_const _ p.θ).fun_div ((hi.mul_const b).const_sub p.β) (by simpa using hb.ne')
  have h₂:HasDerivAt (fun t:ℝ=>val p.q (p.A+t*X.A)) (slope p.q p.A*X.A) 0:=by
    simpa only [one_mul,comp_def] using (dval hp.1 hp.2.2.2).comp_of_eq 0 ((hi.mul_const X.A).const_add p.A) (by simp)
  have hd:=(Keel.smooth_score h.high).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (Fade.derivative hx) (Fade.begin _ _).symm
  exact hd.unique ((h₁.fun_sub h₂).congr_of_eventuallyEq hc)
theorem crossing (h:Water v) (hs:valueS v=0):fderiv ℝ valueS v (left v)=
    (4-2*v.1.1-(1+2*v.1.1)*v.2.1)/((1-v.1.1)*(1+v.2.1)^4):=by
  let p:=decode v
  obtain ⟨w,k⟩:=h.peak
  have hw:Focus.Weak p:=(focus k h.weak).2
  obtain ⟨ht,he⟩:=Fade.controls hw
  have hb:=hw.beta
  have ha:=hw.pos
  have hk:=sub_pos.mpr hw.hi
  have hh:p.θ=val p.q p.A*p.β:=(div_eq_iff hb.ne').mp ((sub_eq_zero.mp hs).trans (eq_val ha hw.hi))
  rw [left,driftS h _ ht]
  change p.θ*((Fade.drift p).e+Fade.M p*ChamberResponse.yA p)/p.β^2-slope p.q p.A*ChamberResponse.yA p=
    (4-2*p.q-(1+2*p.q)*p.A)/((1-p.q)*(1+p.A)^4)
  rw [he,hh]
  unfold val slope ChamberResponse.yA Params.k
  field_simp;ring
theorem crossed (h:Water v) (hs:valueS v=0) (ha:Fade.start v.1.1<v.2.1):fderiv ℝ valueS v (left v)<0:=by
  have hq:0<v.1.1:=h.high.mode.2.2.1
  have hk:0<1-v.1.1:=sub_pos.mpr h.high.mode.2.2.2
  have hu:0<v.2.1:=h.high.mode.1
  rw [crossing h hs]
  apply div_neg_of_neg_of_pos _ (by positivity)
  unfold Fade.start at ha
  rw [div_lt_iff₀ (by positivity)] at ha
  linarith only [ha]
theorem matched (h:Water v) (hs:valueS v=0) (ha:Fade.start v.1.1=v.2.1):fderiv ℝ valueS v (left v)=0:=by
  have hq:0<v.1.1:=h.high.mode.2.2.1
  rw [crossing h hs,←ha,Fade.start,mul_div_cancel₀ _ (by positivity),sub_self,zero_div]
end Chambers.Sct.Jump.Shoal.Wake
