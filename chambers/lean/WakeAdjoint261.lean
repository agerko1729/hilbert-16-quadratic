import WakeCourse261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Wake
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {w:Site→Plane} {x y z:ℝ} {c:Knot v}

open Inlet (Sheet)
variable {a:Sheet} {p:Params}

namespace Gauge
open ChamberTimeIntegral (Column clock trace_deriv perturb)
open ChamberResponse (yA ye yj diry)
def baseY (p:Params):Column:=⟨yA p,ye p,yj p-ChamberResponse.b p⟩
def P (p:Params) (m:Plane):=p.q*m.1^2+(1-p.A+m.2)*m.1+p.C*m.2^2+p.e*m.2+p.j
def Q (p:Params) (m:Plane):=m.1*m.2+p.A/(1+2*p.q)
def ce (p:Params):=p.C*p.A+p.e
def Z (p:Params) (m:Plane):=m.1*m.2+p.C*m.2^2+p.q*p.t*m.1+ce p*m.2+(1+p.q)*p.t^2+
  (P p m*m.2-Q p m*m.1)/(1+p.A)
def P₁ (p:Params) (m:Plane):=(2*p.q*m.1+1-p.A+m.2)*P p m+(m.1+2*p.C*m.2+p.e)*Q p m
def Q₁ (p:Params) (m:Plane):=P p m*m.2+m.1*Q p m
def Z₁ (p:Params) (m:Plane):=P p m*(m.2+p.q*p.t)+Q p m*(m.1+2*p.C*m.2+ce p)+
  (P₁ p m*m.2-Q₁ p m*m.1)/(1+p.A)
theorem ell (h:Focus.Weak p):ChamberResponse.ell p=ce p:=by
  have ha:=h.pos
  unfold ChamberResponse.ell ce
  rw [Fade.ja h];field_simp;ring
theorem T (p:Params) (m:Plane):p.field.trace m=(1+2*p.q)*m.1+1-p.A+m.2:=by
  simp [Params.field,FourCycles.Field.trace,Poly.dx,Poly.dy];ring
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
theorem transfer (h:Focus.Weak p) (m:Plane):Z₁ p m-p.field.trace m*Z p m=
    ChamberTimeIntegral.det (perturb p (baseY p) m) (p.field.eval m):=by
  have ha:=h.pos
  have hh:=h.den
  have hh':0<1+p.q*2:=by linarith only [hh]
  rw [T,p.field_eval]
  unfold Z₁ Z P₁ Q₁ P Q ChamberTimeIntegral.det perturb baseY ChamberResponse.b
  rw [ell h]
  simp only [ce,diry,yA,ye,yj,Params.k]
  rw [Fade.ja h]
  unfold Params.t
  field_simp [hh.ne',hh'.ne'];ring
variable {q:ℝ→Plane}
theorem rateZ (hz:p.field.Solution q) (t:ℝ):HasDerivAt (fun t=>Z p (q t)) (Z₁ p (q t)) t:=by
  have hh:=hz t
  rw [Params.field_eval] at hh
  have X:HasDerivAt (fun t=>(q t).1) (P p (q t)) t:=hh.fst
  have Y:HasDerivAt (fun t=>(q t).2) (Q p (q t)) t:=hh.snd
  have U:HasDerivAt (fun t=>P p (q t)) (P₁ p (q t)) t:=by
    have h₁:=((X.fun_pow 2).const_mul p.q).fun_add ((Y.const_add (1-p.A)).fun_mul X)
    refine (((h₁.fun_add ((Y.fun_pow 2).const_mul p.C)).fun_add (Y.const_mul p.e)).add_const p.j).congr_deriv ?_
    simp only [P₁,Nat.cast_ofNat,Nat.reduceSub,pow_one];ring
  have V:HasDerivAt (fun t=>Q p (q t)) (Q₁ p (q t)) t:=(X.fun_mul Y).add_const _
  have h₁:=(X.fun_mul Y).fun_add ((Y.fun_pow 2).const_mul p.C)
  have h₂:=((h₁.fun_add (X.const_mul (p.q*p.t))).fun_add (Y.const_mul (ce p))).add_const ((1+p.q)*p.t^2)
  refine (h₂.fun_add (((U.fun_mul Y).fun_sub (V.fun_mul X)).div_const (1+p.A))).congr_deriv ?_
  simp only [Z₁,Nat.cast_ofNat,Nat.reduceSub,pow_one];ring
theorem primitive (h:Focus.Weak p) (hz:p.field.Solution q) (s t:ℝ):
    HasDerivAt (fun t=>ChamberTimeIntegral.trace p q s t*Z p (q t)) (clock p q s (baseY p) t) t:=by
  refine ((trace_deriv hz s t).fun_mul (rateZ hz t)).congr_deriv ?_
  rw [clock,←transfer h];ring
end Gauge
end Chambers.Sct.Jump.Shoal.Wake
