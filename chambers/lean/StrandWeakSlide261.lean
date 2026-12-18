import StrandWeakMove261

/-! Polynomial motions preserving the sign of trace
    throughout the well. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Fade
open FourCycles Confinement
variable {u v:Site} {a:Site→Plane} {f:Coeff} {x:ℝ}
open ChamberTimeIntegral (Column jDir eDir)
open ChamberResponse (yA ye yj b)
open Wire (vector Panel)
variable {p:Params} {c:Knot v}
def speed (X:Column) (v:Site):= -(2*v.1.2*v.2.1+v.2.2.1)*X.A-v.2.1*X.e
def bend (X:Column) (v:Site):= -v.1.2*X.A^2-X.e*X.A
def slide (X:Column) (z:Site×ℝ):Site:=(z.1.1,z.1.2.1+z.2*X.A,z.1.2.2.1+z.2*X.e,
    z.1.2.2.2+z.2*speed X z.1+z.2^2*bend X z.1)
variable {X:Column} {t y:ℝ}
@[simp] theorem begin (X:Column) (w:Site):slide X (w,0)=w:=by simp [slide]
theorem sliding (X:Column) (v:Site):Move v (slide X):=by
  refine ⟨?_,.of_forall (begin X)⟩
  unfold slide speed bend;apply ContDiffAt.analyticAt;fun_prop
theorem speed_eq (h:tangent (decode v) X):speed X v=X.j:=by
  unfold tangent decode at h
  dsimp only at h
  unfold speed;linarith only [h]
theorem derivative (h:tangent (decode v) X):HasDerivAt (fun t:ℝ=>slide X (v,t)) (vector X) 0:=by
  have hi:=hasDerivAt_id' (0:ℝ)
  have hd (a b:ℝ):HasDerivAt (fun t:ℝ=>a+t*b) b 0:=by simpa using (hi.mul_const b).const_add a
  have hh:=((hd v.2.2.2 (speed X v)).fun_add ((hi.fun_pow 2).mul_const (bend X v)))
  unfold slide vector
  dsimp only
  refine (hasDerivAt_const (0:ℝ) v.1).prodMk ((hd _ _).prodMk ((hd _ _).prodMk ?_))
  simpa only [speed_eq h,Nat.reduceSub,pow_one,mul_zero,zero_mul,add_zero] using hh

theorem roots (hq:0<v.1.1) (ha:0<v.2.1) (ha':0<(slide X (v,t)).2.1):
    (decode (slide X (v,t))).R (decode (slide X (v,t))).A=(decode v).R (decode v).A:=by
  have hn:1+2*v.1.1≠0:=by positivity
  rw [Params.R_at_A _ ha'.ne' hn,Params.R_at_A _ ha.ne' hn]
  unfold Params.t decode slide speed bend
  dsimp only;ring
theorem alpha (hq:0<v.1.1) (ha:0<v.2.1) (ha':0<(slide X (v,t)).2.1):
    (decode (slide X (v,t))).α=(decode v).α*((1+v.2.1)/(1+(slide X (v,t)).2.1)):=by
  rw [Params.α,Params.α,roots hq ha ha']
  change -(decode v).R (decode v).A/(1+(slide X (v,t)).2.1)=
    -(decode v).R (decode v).A/(1+v.2.1)*_
  field_simp

theorem rate (hy:y≠0) (h:tangent (decode v) X):
    HasDerivAt (fun t:ℝ=>(decode (slide X (v,t))).R y) (Wire.changeR (decode v) X y) 0:=by
  let m:=X.A^2*((decode v).t/y+(decode v).q*(decode v).t^2/y^2)+bend X v
  let e:=Wire.changeR (decode v) X y
  have he:(fun t:ℝ=>(decode (slide X (v,t))).R y)=(fun t=>(decode v).R y+t*e+t^2*m):=by
    ext t
    rw [Params.R_expand _ hy,Params.R_expand _ hy]
    unfold e Wire.changeR m ChamberResponse.stationary Params.t decode slide
    dsimp only;rw [speed_eq h];ring
  rw [he]
  have hi:=hasDerivAt_id' (0:ℝ)
  simpa only [Nat.reduceSub,one_mul,pow_one,mul_zero,zero_mul,add_zero] using
    (((hi.mul_const e).const_add ((decode v).R y)).fun_add ((hi.fun_pow 2).mul_const m))

theorem active (h:Focus.Weak (decode v)) (hw:Well (decode v)) (hs:0<score (decode v)):Active v (slide (drift (decode v))):=by
  intro y hy he
  rw [(rate hy.ne (controls h).1).deriv]
  simpa only [neg_neg] using escapes h hw hs (-y) ⟨neg_pos.mpr hy,by rwa [neg_neg]⟩
end Chambers.Sct.Jump.Fade
