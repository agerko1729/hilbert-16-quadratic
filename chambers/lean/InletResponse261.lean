import InletFlow261

/-! The weak variation at fixed leading ratio and C/B²
    has a polynomial adjoint correction. Its remaining
    scalar pressure is the unnormalized first coefficient. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
variable (a:Sheet)
def N:=a.P*(1+a.q)+a.B*a.q
def M:=a.N-a.B
def Λ:=a.Z*(a.q+a.B+a.C-1)+(a.Z*a.q-a.P)*a.Δ
def a0:= -a.Δ*a.Z
def a1:=a.Z^2
def a2:=a.P*a.a0-a.a1+a.Λ
def a3:=(1+a.q)*(a.M-a.P)
def a4:=(1+a.q)*a.a1-2*a.a3
def a5:=(1+a.q)*a.B*a.C+a.P*(a.q+2)*a.C-(a.Δ+1)*a.N
def db:=a.B*a.M
def dc:=2*a.C*a.M
def de:=2*(1+a.Δ)*a.a3+2*a.q*a.a2+a.Λ-2*a.a5
def dir:Coeff:=![0,0,-a.de,0,a.db,a.dc,0,0,0,0,0,0]
def poly (p:Plane):=a.a0+a.a1*p.1+a.a2*p.2+a.a3*p.1^2*(1+p.2)+
  a.a4*p.1*p.2+a.a5*p.2^2+a.B*a.N*p.1*p.2^2+a.C*a.N*p.2^3
def dp (p v:Plane):=a.a1*v.1+a.a2*v.2+a.a3*(2*p.1*v.1*(1+p.2)+p.1^2*v.2)+
  a.a4*(v.1*p.2+p.1*v.2)+2*a.a5*p.2*v.2+a.B*a.N*(v.1*p.2^2+2*p.1*p.2*v.2)+3*a.C*a.N*p.2^2*v.2
theorem rate {z:ℝ→Plane} {v:Plane} (hz:HasDerivAt z v s):HasDerivAt (a.poly ∘ z) (a.dp (z s) v) s:=by
  have hx:HasDerivAt (fun u=>(z u).1) v.1 s:=hz.fst
  have hy:HasDerivAt (fun u=>(z u).2) v.2 s:=hz.snd
  have h:=((hx.const_mul a.a1).const_add a.a0).fun_add (hy.const_mul a.a2)
  have h:=h.fun_add (((hx.fun_pow 2).const_mul a.a3).fun_mul (hy.const_add 1))
  have h:=(h.fun_add ((hx.const_mul a.a4).fun_mul hy)).fun_add ((hy.fun_pow 2).const_mul a.a5)
  have h:=h.fun_add ((hx.const_mul (a.B*a.N)).fun_mul (hy.fun_pow 2))
  refine (h.fun_add ((hy.fun_pow 3).const_mul (a.C*a.N))).congr_deriv ?_
  simp [dp];ring
set_option maxHeartbeats 1500000 in
theorem response (p:Plane):a.dp p (vel (a.F 0) p)=tr (a.F 0) p*a.poly p+
    wedge (vel a.dir p) (vel (a.F 0) p)+a.Λ*(vel (a.F 0) p).2:=by
  simp [dp,poly,tr,vel,hom,F,wedge,dir]
  unfold db dc de a5 a4 a3 a2 a1 a0 Λ M N Z P;ring
theorem variation:Hit.Change (a.F 0) a.dir a.poly (fun _=>a.Λ):=by
  intro z s hz
  rw [←a.response]
  exact a.rate hz
theorem descends (hq:0<a.q) (hb:0<a.B) (hl:0<a.Λ)
    (hr:Hit.Ready (a.F 0,x)) (he:Hit.D (a.F 0,x)=0):∃b,fderiv ℝ Hit.D (a.F 0,x) (a.dir,b)<0:=by
  exact Hit.Change.down (q:=a.q) (B:=a.B) (C:=a.C) (d:=a.Δ) (t:=0) a.variation
    ⟨continuous_const,fun _=>hl.le,fun _ _=>hl⟩ hq (by simpa) hr he
variable {a}
theorem Valid.res (h:a.Valid):a.Λ=a.sign*a.Δ:=by unfold Λ sign;rw [h.sum_val];ring
theorem Rich.west (h:a.Rich):a.M<0:=by
  have hk:0≤1-a.q:=by linarith only [h.1]
  unfold M N P
  linarith only [h.1,mul_le_mul_of_nonneg_right h.2.1 hk]
set_option maxHeartbeats 1200000 in
theorem opens (he:a.u=a.v):(1-a.u)*((1-a.u)*(a.db*a.u+a.dc)-a.de*a.u)= -a.u^2*a.Λ:=by
  unfold db dc de a5 a3 a2 a1 a0 Λ M N Z P B C Δ
  rw [←he];ring
end Sheet

end Chambers.Sct.Inlet
