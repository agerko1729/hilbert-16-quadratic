import LagoonNorth261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon.Keel.North
variable {X:Keel} (h:X.North)
include h
theorem toll:X.z^2<X.m:=by
  apply (lt_div_iff₀ (mul_pos h.nr h.ni)).mpr
  linarith only [h.sound.axis,mul_lt_mul_of_pos_right h.hw (mul_pos (sq_pos_of_ne_zero h.sound.z) h.ni)]
theorem sz:X.z^2<1:=h.toll.trans (by linarith only [h.guard_m,mul_pos h.hm h.he])
theorem floor: -1<X.z:=by linarith only [h.sz,sq_nonneg (1+X.z)]
theorem lowA:1-X.e*X.z^2≤X.A:=by
  rw [h.ratio]
  have he:X.e<1:=by unfold Keel.e;linarith only [h.q.2,mul_nonneg h.q.1.le h.i]
  have hv:0<1-X.e*X.z^2:=by linarith only [he,mul_lt_mul_of_pos_left h.sz h.he]
  linarith only [mul_nonneg (mul_nonneg h.i h.hm.le) hv.le]
theorem lowB:X.e*X.z^2≤1+X.B:=by
  rw [h.budget]
  have he:X.e*X.r≤1+X.e:=by
    unfold Keel.e;linarith only [h.span,mul_nonneg (mul_nonneg h.q.1.le h.i) (sub_nonneg.mpr h.r.le)]
  have ht:X.e*X.z^2≤(1+X.e)*X.z^2/X.r:=(le_div_iff₀ h.nr).mpr (by linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg X.z)])
  linarith only [ht,h.guard_m]
theorem K_low: -2<X.κ:=by
  have he:=h.lowA
  unfold A at he
  linarith only [he,h.lowB,mul_pos h.he (sq_pos_of_ne_zero h.sound.z)]
theorem B_lim:X.B∈Ioo (-1) 0:=by
  constructor
  · linarith only [h.lowB,mul_pos h.he (sq_pos_of_ne_zero h.sound.z)]
  rw [h.sound.B_eq]
  linarith only [sq_nonneg X.z,mul_neg_of_pos_of_neg h.d h.hz,mul_pos h.q.1 h.hL]
theorem idx_le:X.L≤2 ∧ X.L≤2*(X.r-1):=by
  have he:=h.hn;unfold n at he
  constructor
  · linarith only [he,h.sz]
  linarith only [h.sound.idx_eq,mul_nonneg (sub_nonneg.mpr h.r.le) (sub_nonneg.mpr h.sz.le),
    mul_nonneg (sub_nonneg.mpr h.r.le) h.hL.le]
theorem width:0<X.width:=by
  have he:X.z^2*(1-X.i)<X.L:=by
    apply lt_of_mul_lt_mul_left _ h.nr.le
    have ht:=(lt_div_iff₀ (mul_pos h.nr h.ni)).mp h.toll
    linarith only [ht,h.sound.idx_eq,mul_nonneg (sub_nonneg.mpr h.r.le) (sq_nonneg X.z)]
  have ht:=h.lowA
  unfold Keel.e at ht
  unfold Keel.width
  linarith only [ht,mul_lt_mul_of_pos_left he h.q.1]
theorem hC:X.C<0:=by rw [h.sound.C_eq];exact mul_neg_of_neg_of_pos h.hz h.width
theorem distance:0<X.I ∧ X.d<2*X.I ∧ X.I<X.d+2:=by
  have hv:0<Real.sqrt (1+X.z^2):=by positivity
  have hl:1≤Real.sqrt (1+X.z^2):=by nlinarith only [hv,Real.sq_sqrt (show 0≤1+X.z^2 by positivity),sq_nonneg X.z]
  have hh:Real.sqrt (1+X.z^2)<2:=by nlinarith only [Real.sq_sqrt (show 0≤1+X.z^2 by positivity),h.sz]
  have hk:=mul_pos_of_neg_of_neg h.hk h.hz
  have hu:0<X.I:=div_pos (add_pos h.d hk) hv
  have hr:X.I*Real.sqrt (1+X.z^2)=X.d+X.κ*X.z:=div_mul_cancel₀ _ hv.ne'
  refine ⟨hu,by linarith only [hr,hk,mul_lt_mul_of_pos_left hh hu],?_⟩
  linarith only [hr,mul_le_mul_of_nonneg_left hl hu.le,mul_lt_mul_of_neg_left h.floor h.hk,h.K_low]
theorem at_zero (he:X.i=0):X.A=1-X.Q*X.z^2:=by rw [h.ratio,Keel.e,he];ring
theorem zero_bound (he:X.i=0) (hf:X.base.first≤0): X.d*(2+X.κ)<8*X.Q ∧ X.d*(2+X.κ)<8*(X.r-1):=by
  have hu:X.A≤1:=by rw [h.at_zero he];exact sub_le_self _ (mul_nonneg h.q.1.le (sq_nonneg _))
  have h₁:2+X.κ≤2*(1+X.B):=by unfold A at hu;linarith only [hu]
  have h₂: -X.C≤X.Q*X.L:=by
    rw [h.sound.C_eq]
    have hv:X.width≤X.Q*X.L:=by unfold Keel.width;linarith only [hu]
    linarith only [hv,mul_lt_mul_of_pos_right h.floor h.width]
  rw [X.ell] at hf
  have hp:X.d*(2+X.κ)<4*(X.Q*X.L):=by
    linarith only [mul_le_mul_of_nonneg_left h₁ h.d.le,hf,h₂,mul_lt_mul_of_neg_right h.K_low h.hC]
  exact ⟨by linarith only [hp,mul_le_mul_of_nonneg_left h.idx_le.1 h.q.1.le],
    by linarith only [hp,mul_lt_mul_of_pos_right h.q.2 h.hL,h.idx_le.2]⟩
end Lagoon.Keel.North
end Chambers.Sct.Inlet
