import InletSea261
import InletForce261

/-! Coordinate drift for simultaneous variation of the
    marked height, the remote node and the secant velocity. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
open Chambers.Sct.Inlet.Hit (Y Q)
variable (a:Sheet) (c:ℝ)
def wheel:=(a.w-a.v)/(a.v-1)
def pace:=a.q*(1+a.wheel)
def fall (t c:ℝ):= -2*t-2*(1+a.q)+a.q*(a.u+a.v)-a.pace*c*a.σ t
def dB:=a.q*(a.u+a.v+a.w-a.wheel)
def dC:=a.q*a.u*a.v*(a.wheel-3*a.w)
def dΔ:=a.q*((a.u+a.v-2*a.u*a.v)*(1-a.w)+(1-a.u)*(1-a.v)*(a.w-a.wheel))
def oar (t c:ℝ):Coeff:=![0,a.fall t c,-a.fall t c-a.dΔ,0,a.fall t c+a.dB,a.dC,0,0,0,0,0,0]
def Pk (t:ℝ) (p:Plane):=(vel (a.F t) p).1
def Px (t:ℝ) (p:Plane):=1+t+2*a.q*p.1+(a.B+t)*p.2
def Py (t:ℝ) (p:Plane):= -1-t-a.Δ+(a.B+t)*p.1+2*a.C*p.2
def firstW (t:ℝ) (p:Plane):=Q p*(1-p.1)-Y p*a.Pk t p
def fieldW (t:ℝ) (p:Plane):= -2*a.Pk t p-(1-p.1)*a.Px t p-Y p*a.Py t p
def fluxW (t c:ℝ) (p:Plane):=a.pace*(gap a.v p*a.wall p - c*a.σ t*Q p)
theorem wheel_prop (hv:1<a.v):a.wheel*(a.v-1)=a.w-a.v:=div_mul_cancel₀ _ (sub_pos.mpr hv).ne'
theorem oar_prop (hv:1<a.v):wedge (vel (a.oar t c) p) (vel (a.F t) p)=Q p*(a.fieldW t p+a.fluxW t c p):=by
  have he:a.w=a.v+a.wheel*(a.v-1):=by linarith only [a.wheel_prop hv]
  have hh:(vel (a.oar t c) p).1=a.fieldW t p+a.fluxW t c p:=by
    simp [vel,hom,fieldW,Pk,Px,Py,fluxW,oar,fall,dΔ,dB,dC,F,pace,B,C,Δ,σ,Y,Q,gap,wall]
    rw [he];ring
  have hz:(vel (a.oar t c) p).2=0:=by simp [vel,hom,oar]
  unfold wedge;rw [hz,hh,a.transverse];unfold Q Y;ring
theorem dfirstW {z:ℝ→Plane} (hz:HasDerivAt z (vel (a.F t) (z s)) s):
    HasDerivAt (a.firstW t ∘ z) (tr (a.F t) (z s)*a.firstW t (z s)+Q (z s)*a.fieldW t (z s)) s:=by
  have dx:HasDerivAt (fun u=>(z u).1) (a.Pk t (z s)) s:=hz.fst
  have dy:HasDerivAt (fun u=>(z u).2) _ _:=hz.snd
  rw [a.transverse] at dy
  have dY:HasDerivAt (Y ∘ z) (Q (z s)) s:=dy.const_add 1
  have dQ:HasDerivAt (Q ∘ z) _ _:=((dx.const_sub 1).fun_mul dY).const_sub 1
  have dP:HasDerivAt (a.Pk t ∘ z) (a.Px t (z s)*a.Pk t (z s)+a.Py t (z s)*Q (z s)) s:=by
    have he:a.Pk t ∘ z=fun u=>(1+t)*(z u).1+(-1-t-a.Δ)*(z u).2+a.q*(z u).1^2+
        (a.B+t)*((z u).1*(z u).2)+a.C*(z u).2^2:=by funext u;simp [Pk,F,vel,hom];ring
    rw [he]
    refine (((((dx.const_mul _).fun_add (dy.const_mul _)).fun_add ((dx.fun_pow 2).const_mul _)).fun_add
      ((dx.fun_mul dy).const_mul _)).fun_add ((dy.fun_pow 2).const_mul _)).congr_deriv ?_
    simp [Q,Y,Px,Py];ring
  have he:tr (a.F t) (z s)=a.Px t (z s)-(1-(z s).1):=by simp [F,tr,Px];ring
  refine ((dQ.fun_mul (dx.const_sub 1)).fun_sub (dY.fun_mul dP)).congr_deriv ?_
  rw [he];simp [firstW,fieldW];ring
end Sheet
end Chambers.Sct.Inlet
