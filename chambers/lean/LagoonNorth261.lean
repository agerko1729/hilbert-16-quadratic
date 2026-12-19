import LagoonPilot261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon.Keel
variable (X:Keel)
def I:=(X.d+X.κ*X.z)/Real.sqrt (1+X.z^2)
def n:=1+X.z^2-X.L
def m:=(X.r-1)/(X.r*(1-X.i))
def e:=X.Q*(1-X.i)
def sigma:=(X.decode true).sheet.σ 0
def width:=X.A-1+X.Q*X.L
theorem ell:X.base.first=X.d*(1+X.B)-X.κ*X.C:=by unfold Base.first SecWeak.ell base Base.a Base.b Base.d Base.h A;ring
@[fun_prop] theorem cI:Continuous I:=by unfold I;fun_prop (disch:=intro x;positivity)
@[fun_prop] theorem cn:Continuous n:=by unfold n;fun_prop
structure North:Prop where
  sound:X.Sound
  q:X.Q∈Ioo 0 1
  i:0≤X.i
  m:X.i<1
  r:1<X.r
  w:X.r≤X.w
  d:0<X.d
  sig:0≤X.sigma
variable {X}
namespace Sound
variable (h:X.Sound)
include h
theorem radius:X.n*X.r=1+X.z^2:=mul_div_cancel₀ _ h.denom
theorem idx_eq:X.r*X.L=(X.r-1)*(1+X.z^2):=by have he:=h.radius;unfold n at he;linarith only [he]
theorem trace:X.d*X.r=X.z*((1+X.Q)*(1+X.r)-X.Q*(X.i+X.w)):=by
  rw [X.plus,S,mul_div_cancel₀ _ h.q];field_simp [h.z];ring
theorem axis:X.Q*X.z^2*(1-X.i)*(X.w-1)=X.r-1:=by
  have he:=X.times h.gap.le
  rw [J] at he
  field_simp [h.q,h.z] at he
  linarith only [he]
theorem B_eq:X.B= -X.z^2+X.d*X.z-X.Q*X.L:=by rw [Q,div_mul_cancel₀ _ h.idx];ring
theorem C_eq:X.C=X.z*X.width:=by unfold C width Q;rw [div_mul_cancel₀ _ h.idx];unfold A;ring
theorem K_eq:X.κ=X.d*X.z-(1+2*X.Q)*X.L:=by rw [Q];field_simp [h.idx];unfold L A;ring
theorem A_eq:X.r*X.A=(1+X.Q*(X.w-1)*X.z^2)*(1-X.e*X.z^2):=by
  have hj:=h.idx_eq
  unfold L at hj
  unfold e
  linear_combination -hj-X.z*h.trace+X.Q*X.z^2*h.axis
theorem ci:ContinuousAt Keel.i X:=by have:=h.cs;have:=h.cg;unfold i;fun_prop
theorem cw:ContinuousAt Keel.w X:=by have:=h.cs;have:=h.cg;unfold w;fun_prop
theorem csig:ContinuousAt sigma X:=by
  have hc:Continuous (fun Y:Tank=>Y.sheet.σ 0):=by unfold Sheet.σ;fun_prop
  exact hc.continuousAt.comp (h.cont true)
end Sound
theorem Valid.north (h:X.Valid true):X.North:=by
  have hs:=h.2.1
  refine ⟨h.1,hs.good.1,hs.pos.1.le,hs.pos.2.1,hs.pos.2.2,hs.good.sorted.2.1.le,h.2.2,?_⟩
  exact (pos_of_mul_pos_right (((X.decode true).signs true).mp hs).2.2 (sub_nonneg.mpr hs.good.sorted.1.le)).le
namespace North
variable (h:X.North)
include h
theorem hz:X.z<0:=by
  by_contra! he
  exact h.sound.omega.not_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.r.le) he)
theorem nr:0<X.r:=one_pos.trans h.r
theorem ni:0<1-X.i:=sub_pos.mpr h.m
theorem hL:0<X.L:=pos_of_mul_pos_right (h.sound.idx_eq.symm ▸ mul_pos (sub_pos.mpr h.r) (by positivity)) h.nr.le
theorem hn:0<X.n:=pos_of_mul_pos_left (h.sound.radius.symm ▸ (by positivity)) h.nr.le
theorem hk:X.κ<0:=by
  rw [h.sound.K_eq]
  have hp:=h.q.1
  linarith only [mul_neg_of_pos_of_neg h.d h.hz,mul_pos (show 0<1+2*X.Q by positivity) h.hL]
theorem hw:X.r<X.Q*(X.w-1):=by
  have hp:(1+X.Q)*(1+X.r)-X.Q*(X.i+X.w)<0:=neg_of_mul_pos_right
    (h.sound.trace ▸ mul_pos h.d h.nr) h.hz.le
  linarith only [hp,mul_pos h.q.1 (sub_pos.mpr (h.m.trans h.r))]
theorem strict:X.r<X.w:=by
  linarith only [h.hw,mul_pos (sub_pos.mpr h.q.2) (sub_pos.mpr (h.r.trans_le h.w))]
theorem he:0<X.e:=mul_pos h.q.1 h.ni
theorem hm:0<X.m:=div_pos (sub_pos.mpr h.r) (mul_pos h.nr h.ni)
theorem guard_m:X.m*(1+X.e)≤1:=by
  have he:=h.sig
  rw [sigma,Sheet.sigma] at he
  change 0≤1-X.i-(X.r-1)*(X.Q+(1-X.Q)*X.i) at he
  unfold Keel.m Keel.e
  rw [div_mul_eq_mul_div,div_le_iff₀ (mul_pos h.nr h.ni)]
  linarith only [he]
theorem span:X.Q*(X.r-1)≤1:=by
  have he:=h.sig
  rw [sigma,Sheet.sigma] at he
  change 0≤1-X.i-(X.r-1)*(X.Q+(1-X.Q)*X.i) at he
  linarith only [he,h.i,mul_nonneg (mul_nonneg (sub_nonneg.mpr h.r.le) (sub_nonneg.mpr h.q.2.le)) h.i]
theorem ratio:X.A=(1+X.i*X.m)*(1-X.e*X.z^2):=by
  have he:X.r*(1+X.i*X.m)=1+X.Q*(X.w-1)*X.z^2:=by
    unfold Keel.m
    field_simp [h.nr.ne',h.ni.ne']
    linarith only [h.sound.axis]
  apply mul_left_cancel₀ h.nr.ne'
  rw [←mul_assoc,he,h.sound.A_eq]
theorem budget:X.B= -X.m*(1+X.e)+(1+X.e)*X.z^2/X.r:=by
  have hi:X.d*X.z=1+2*X.z^2-X.L-X.A:=by unfold L;ring
  rw [h.sound.B_eq,hi,h.ratio]
  unfold Keel.e Keel.m
  field_simp [h.nr.ne',h.ni.ne']
  linear_combination -(1+X.Q)*(1-X.i)*h.sound.idx_eq
end North
end Lagoon.Keel
end Chambers.Sct.Inlet
