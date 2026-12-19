import LagoonBeam261
import LagoonLean261

/-! Explicit integral curves of the horizontal square, using the
    slope instead of the saddle trace as parameter. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon.Sec
variable (c:Sec)
def I:=(c.d+c.κ*c.α)/Real.sqrt (1+c.α^2)
def Z(t:ℝ):=c.α+t*c.z'
def U(t:ℝ):=c.I*Real.sqrt (1+(c.Z t)^2)-c.κ*c.Z t
def V(t:ℝ):=(c.U t*c.Z t-c.κ)/c.P
def mn(t:ℝ):= -c.V t/(1+(c.Z t)^2)
def root(t:ℝ):=1/(1+c.mn t)
def bend(t:ℝ):Sec:=((c.q,c.root t),((1-c.root t)/c.Z t,c.root t*(c.U t/c.Z t-c.P)))
def bn(t:ℝ):= -(c.Z t)^2+c.U t*c.Z t-c.q*c.V t
def an(t:ℝ):=1+c.κ-2*c.bn t
def hn(t:ℝ):=c.U t+c.Z t*(c.an t-1+c.q*c.V t)
def arc(t:ℝ):Base:=(((c.an t,c.bn t),(c.hn t,c.U t)),0)
theorem z0:c.Z 0=c.α:=by simp [Z]
theorem u0:c.U 0=c.d:=by
  rw [U,z0,I,div_mul_cancel₀ _ (by positivity),add_sub_cancel_right]
theorem v0(hp:c.P≠0):c.V 0=c.idx:=by rw [V,u0,z0,key];field_simp;ring
theorem b0(hp:c.P≠0):c.bn 0=c.B:=by rw [bn,v0 _ hp,z0,u0];rfl
theorem a0(hp:c.P≠0):c.an 0=c.A:=by rw [an,b0 _ hp];unfold κ Glide.K model Base.a Base.b;ring
theorem arc0(hp:c.P≠0):c.arc 0=c.model:=by rw [arc,hn,a0 _ hp,b0 _ hp,u0,z0,v0 _ hp];unfold model C;rw [add_comm c.d]
theorem dz:HasDerivAt c.Z c.z' 0:=by
  unfold Z
  simpa only [one_mul] using ((hasDerivAt_id' 0).mul_const c.z').const_add c.α
variable {c} (h:c.Live) (hp:c.P≠0)
include h hp
theorem Live.du:HasDerivAt c.U 1 0:=by
  have ha:=((c.dz.fun_pow 2).const_add 1).sqrt (by positivity)
  refine ((ha.const_mul c.I).fun_sub (c.dz.const_mul c.κ)).congr_deriv ?_
  have he:=h.spin hp
  simp [z0,I]
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  linear_combination he
theorem Live.dv:HasDerivAt c.V c.l' 0:=by
  refine ((((h.du hp).fun_mul c.dz).sub_const c.κ).div_const c.P).congr_deriv ?_
  rw [z0,u0,one_mul];rfl
theorem Live.db:HasDerivAt c.bn c.b' 0:=by
  refine ((((c.dz.fun_pow 2).neg).fun_add ((h.du hp).fun_mul c.dz)).fun_sub ((h.dv hp).const_mul c.q)).congr_deriv ?_
  rw [u0,z0];unfold b' l'
  field_simp;unfold P;ring
theorem Live.da:HasDerivAt c.an (-2*c.b') 0:=by
  refine (((h.db hp).const_mul 2).const_sub (1+c.κ)).congr_deriv ?_;ring
theorem Live.dh:HasDerivAt c.hn c.h' 0:=by
  refine ((h.du hp).fun_add (c.dz.fun_mul (((h.da hp).sub_const 1).fun_add ((h.dv hp).const_mul c.q)))).congr_deriv ?_
  rw [a0 _ hp,v0 _ hp,z0];unfold h';ring
theorem Live.derivative:HasDerivAt c.arc (Hold.E c.steer) 0:=by
  have he:Hold.E c.steer=(((-2*c.b',c.b'),(c.h',1)),0):=by unfold Hold.E steer;dsimp;rw [mul_div_cancel₀ _ (by norm_num)]
  rw [he]
  exact (((h.da hp).prodMk (h.db hp)).prodMk ((h.dh hp).prodMk (h.du hp))).prodMk (hasDerivAt_const _ _)
theorem Live.grows:HasDerivAt (fun s=>(c.arc s).first) (c.strength*(1+3*c.α^2)) 0:=by
  have he (s:ℝ):(c.arc s).first=(1+c.κ+c.bn s)*c.U s-c.κ*c.hn s:=by
    unfold arc Base.first SecWeak.ell Base.a Base.b Base.d Base.h an;ring
  simp_rw [he]
  refine ((((h.db hp).const_add (1+c.κ)).fun_mul (h.du hp)).fun_sub ((h.dh hp).const_mul c.κ)).congr_deriv ?_
  rw [←h.gain hp,u0,b0 _ hp]
  unfold Hold.gain κ Glide.K model Base.a Base.b Base.d steer;ring
end Lagoon.Sec
end Chambers.Sct.Inlet
