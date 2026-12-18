import ShoalQuint261
import StrandProper261

/-! Factor the restoring polynomial on the common
    zero-trace and opposite collision surface. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Cove
open FourCycles
variable {v:Site} {m:Plane} {p:Params} {z:ℝ}
open Confinement
abbrev WeakWall:=ChamberWeakWall.Wall
def Remainder (p:Params) (y:ℝ):=p.C*y^3+(p.e+p.A*p.C)*y^2-((p.A-1)*p.t+p.q*p.t^2)*y-p.q*p.A*p.t^2
def tail (p:Params) (z:ℝ):=p.q*p.A*p.t^2/z^2
def rho (p:Params):=p.t/(1+p.A)
def chi (p:Params) (z:ℝ):=(1-z)/p.t
def gap (p:Params) (z:ℝ):=((1+2*p.q)*p.A-1)*z-2*p.q*p.A
def size (p:Params) (z:ℝ):=z/gap p z

theorem high (h:WeakWall p) (hq:0<p.q):High p:=by
  have he:2<p.A:=(Fade.above hq h.hi).trans ((Fade.star h.apos hq).mp h.star)
  exact ⟨Fade.ranges h hq,Fade.bounds h hq,by linarith only [he,h.hi]⟩

structure Seam (p:Params) (z:ℝ):Prop where
  wall:WeakWall p
  q:0<p.q
  left:Wire.Wall p z
  flat:deriv p.R (-z)=0

theorem factor (hp:0<p.A) (hq:0<p.q) (ha:p.α=0) (y:ℝ):
    Rpoly p y=(y-p.A)*Remainder p y:=by
  have hh:=ha
  rw [Params.α,p.R_at_A hp.ne' (by positivity),div_eq_zero_iff] at hh
  have hj:p.j=(1+p.q)*p.t^2-p.C*p.A^2-p.e*p.A:=by
    linarith only [hh.resolve_right (by linarith only [hp])]
  unfold Rpoly Remainder c₁ c₂
  rw [hj];unfold Params.t;field_simp;ring

namespace Seam
variable (h:Seam p z)
include h
theorem pos:0<z:=h.left.1
theorem small:z<1:=lt_of_not_ge fun e=>((high h.wall h.q).low (neg_le_neg e)).ne' h.left.2
theorem den:0<1+2*p.q:=by linarith only [h.q]
theorem tpos:0<p.t:=inv_pos.mpr h.den
theorem base:Remainder p (-z)=0:=by
  have he:=factor h.wall.apos h.q h.wall.zero (-z)
  rw [Rpoly_eq _ (neg_ne_zero.mpr h.pos.ne'),h.left.2,zero_mul] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (sub_neg.mpr ((neg_neg_of_pos h.pos).trans h.wall.apos)).ne
theorem rate:3*p.C*z^2-2*(p.e+p.A*p.C)*z-((p.A-1)*p.t+p.q*p.t^2)=0:=by
  have ha:=hasDerivAt_id' (-z)
  have hd:HasDerivAt (Remainder p) (3*p.C*z^2-2*(p.e+p.A*p.C)*z-((p.A-1)*p.t+p.q*p.t^2)) (-z):=by
    refine (((((ha.fun_pow 3).const_mul p.C).fun_add ((ha.fun_pow 2).const_mul (p.e+p.A*p.C))).fun_sub
      (ha.const_mul ((p.A-1)*p.t+p.q*p.t^2))).sub_const _).congr_deriv ?_
    norm_num;ring
  have hp:HasDerivAt p.R 0 (-z):=by
    rw [←h.flat];exact (slope_deriv p (neg_ne_zero.mpr h.pos.ne')).differentiableAt.hasDerivAt
  have hh:(fun y:ℝ=>p.R y*y^2)=ᶠ[𝓝 (-z)] (fun y=>(y-p.A)*Remainder p y):=by
    filter_upwards [eventually_ne_nhds (neg_ne_zero.mpr h.pos.ne')] with y hy
    rw [←Rpoly_eq _ hy,factor h.wall.apos h.q h.wall.zero]
  have he:= (hp.fun_mul (ha.fun_pow 2)).unique (((ha.sub_const p.A).fun_mul hd).congr_of_eventuallyEq hh)
  rw [h.left.2,h.base,zero_mul,zero_mul,mul_zero,zero_add,zero_add] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (sub_neg.mpr ((neg_neg_of_pos h.pos).trans h.wall.apos)).ne
theorem coefficients:p.C*z^3=2*p.q*p.A*p.t^2-((p.A-1)*p.t+p.q*p.t^2)*z ∧ p.e+p.A*p.C=2*p.C*z-tail p z:=by
  have he:=h.base
  unfold Remainder at he
  have hh:=h.rate
  have ht:=div_mul_cancel₀ (p.q*p.A*p.t^2) (pow_ne_zero 2 h.pos.ne')
  constructor
  · linear_combination 2*he+z*hh
  apply mul_right_cancel₀ (pow_ne_zero 2 h.pos.ne')
  unfold tail;linear_combination -he-z*hh+ht
end Seam
end Chambers.Sct.Jump.Shoal.Cove
