import StressSail261
/-! Explicit inward derivatives on the remaining
faces, including simultaneous boundary contacts. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd.Stress
open SecPair.Base
open Bench (bias)
variable (P : Par) (i : ℝ)
def offset := P.r+(P.x-P.r)*r' P (sail P)-i*(sail P).H
def wide := (P.x-2*P.r)*(P.x^2+P.x*P.r*(2*P.u-1)+P.u*(1-P.u))
def slack := P.r*(-P.x*P.r-2*(1-P.u))+P.x
def H₁ := (P.d-P.r*P.u-P.a*P.x)*bias P+(P.v-P.a*P.u)*P.d
def A₁ := L P*(P.r*J P-i*H₁ P)+(P.x-P.r)*((1+P.r^2)*J P-3*D P)
def A₂ := L P*root P*(P.r*P.d^2+i*P.a*P.d)+(P.x-P.r)*((1+P.r^2)*root P*P.d^2-3*D P)
variable {P}
theorem offset1 : offset P 1=w' P (sail P) := by
  unfold offset w' u';rw [show (sail P).C=1 from rfl];ring
theorem offset2 : offset P 2=y' P (sail P) := by
  unfold offset y' u';rw [show (sail P).C=1 from rfl];ring
theorem Box.assemble (h : Box P) (hd : P.d<0) :
    L P*root P*sum P*offset P i= P.a*root P*A₁ P i+gap P*A₂ P i := by
  have hv :=h.change_r hd
  have hw:=h.price_eq hd
  have hk : (sail P).H*sum P=P.a*(H₁ P-gap P*P.d) := by
    apply mul_right_cancel₀ hd.ne
    have hu:=(h.inbound hd).1
    unfold lead at hu;rw [show (sail P).C=1 from rfl] at hu
    have he : P.d*H₁ P=D P-P.a*J P:=by unfold H₁ D J;ring
    unfold sum at *
    linear_combination (P.a*J P+P.d^2*gap P)*hu+P.a*hw -P.a*he
  unfold offset A₁ A₂ sum at *
  linear_combination (P.x-P.r)*(P.a*J P+P.d^2*gap P)*hv
      -3*(P.x-P.r)*(P.a*root P+gap P)*hw-i*L P*root P*hk

set_option maxHeartbeats 800000 in
theorem radial_wall (hw : W₀ P=0) :
    A₁ P 1= -L P*wide P ∧ A₂ P 1= -2*L P*wide P := by
  have ha : P.a=1-P.u:=by unfold W₀ at hw;linarith only [hw]
  have hv : P.v=P.x*P.r:=by rw [Inject.vval,ha];ring
  unfold A₁ A₂ H₁ L Bench.lamp wide root J D bias d
  rw [ha,hv];constructor <;> ring

set_option maxHeartbeats 800000 in
theorem saddle_wall (hs : landing P=0) :
    A₁ P 2= -L P*(1+P.x^2)*slack P ∧ A₂ P 2= -L P*(P.x-P.r)*(2*P.x-P.r)*slack P := by
  have ha : P.a= -P.x*P.r:=by unfold landing at hs;linarith only [hs]
  have hv : P.v=P.u-1:=by rw [Inject.vval,ha];ring
  unfold A₁ A₂ H₁ L Bench.lamp slack root J D bias d
  rw [ha,hv];constructor <;> ring

namespace Box
variable (h : Box P) (hd : P.d<0) (ha : 0<P.a)
include h hd ha
theorem inward (hw : A₁ P i<0) (hs : A₂ P i≤0) : offset P i<0 := by
  have he:=h.root_pos (h.other_neg (.inl hd))
  have hv:=h.assemble i hd
  apply neg_of_mul_neg_right (a:=L P*root P*sum P) _ (mul_pos (mul_pos h.I_pos he) (h.sum_pos hd)).le
  rw [hv]
  exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (mul_pos ha he) hw) (mul_nonpos_of_nonneg_of_nonpos h.angle hs)
theorem opens_radial (hw : W₀ P=0) : 0< -w' P (sail P) := by
  have hr:=h.other_neg (.inl hd)
  have hx:=h.wall_right hr ha (.inr (.inl hw))
  have ht : 0<wide P := by
    refine mul_pos (by linarith only [hx,hr]) ?_
    rcases le_total (2*P.u) 1 with he|he
    · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (sq_pos_of_pos hx)
        (mul_nonneg_of_nonpos_of_nonpos (mul_neg_of_pos_of_neg hx hr).le (sub_nonpos.mpr he)))
        (mul_nonneg h.low (sub_nonneg.mpr h.high))
    have hv : 0≤P.x*P.r+1-P.u := by
      have hs:=h.seat;unfold landing W₀ at *;linarith only [hs,hw]
    linarith only [mul_nonneg hv (sub_nonneg.mpr he),sq_nonneg (1-P.u),sq_pos_of_pos hx]
  rw [←offset1,neg_pos]
  apply h.inward 1 hd ha
  · rw [(radial_wall hw).1];exact mul_neg_of_neg_of_pos (neg_neg_of_pos h.I_pos) ht
  rw [(radial_wall hw).2]
  exact (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) h.I_pos) ht).le

theorem opens_saddle (hw : landing P=0) : 0< -y' P (sail P) := by
  have hr:=h.other_neg (.inl hd)
  have hx:=h.wall_right hr ha (.inr (.inr hw))
  have ht : 0<slack P := by
    have hs:=h.width
    unfold W₀ landing at *
    exact add_pos (mul_pos_of_neg_of_neg hr (by linarith only [hs,ha,hw])) hx
  rw [←offset2,neg_pos]
  apply h.inward 2 hd ha
  · rw [(saddle_wall hw).1];exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos h.I_pos) (by positivity)) ht
  rw [(saddle_wall hw).2]
  exact (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (neg_neg_of_pos h.I_pos) (by linarith only [hr,hx])) (by linarith only [hr,hx])) ht).le
end Box
end Chambers.Fence.Crowd.Stress
