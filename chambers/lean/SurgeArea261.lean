import SurgeForm261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Surge
open FourCycles (DoubleParams)
variable {p:DoubleParams} {q C:ℝ} {m:Plane} {r:Slice}
structure Area (q C:ℝ) (r:Slice):Prop where
  lo: -(1/2)<q
  hi:q<0
  left:0<L q C
  high:1-q≤ -q*K r
  base:0≤a r
  zero:0≤b r
  gain:(K r*L q C-(1-q)*q*b r)*(K r-1)^2≤K r*(-q*K r-(1-q))*a r
theorem begin (z:p.SmallRegion) (hp:Sink p m):Area p.q p.C (data p):=by
  obtain ⟨_,ha,hb,h,c⟩:=hp
  refine ⟨z.hq,z.hQ,(profit p) ▸ z.hL,h.le,ha.le,(neg_pos.mpr hb).le,?_⟩
  unfold K b a data
  simp only [←profit p,mul_neg,sub_neg_eq_add]
  exact c.le
namespace Area
variable (h:Area q C r)
include h
theorem three:3<K r:=by
  by_contra! he
  linarith only [mul_le_mul_of_nonneg_left he (neg_pos.mpr h.hi).le,h.high,h.lo]
theorem zone:1<K r:=by linarith only [h.three]
theorem k:0<K r:=zero_lt_one.trans h.zone
theorem qpos:0<1-q:=by linarith only [h.hi]
theorem small: (chart q C r).SmallRegion:=by
  have hp:(chart q C r).regular:=by
    refine ⟨h.zone,h.hi.ne,?_,?_,?_⟩ <;> simp only [chart] <;> linarith only [h.hi,h.lo]
  apply FourCycles.DoubleParams.SmallRegion.mk
  all_goals first | exact hp | exact h.lo | exact h.hi | rw [profit];exact h.left
theorem turn:0<L q C*(K r-1)^2:=mul_pos h.left (sq_pos_of_pos (sub_pos.mpr h.zone))
theorem toll:L q C*(K r-1)^2≤(-q*K r-(1-q))*a r:=by
  have hk:=mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h.qpos.le h.hi.le) h.zero
  apply le_of_mul_le_mul_left _ h.k
  nlinarith only [h.gain,mul_nonpos_of_nonpos_of_nonneg hk (sq_nonneg (K r-1))]
theorem mode:0<a r:=pos_of_mul_pos_right (h.turn.trans_le h.toll) (sub_nonneg.mpr h.high)
theorem large:1-q< -q*K r:=sub_pos.mp (pos_of_mul_pos_left (h.turn.trans_le h.toll) h.base)
theorem lead:K r*(-q*K r-(1-q))< -q*(K r-1)^2:=by
  nlinarith only [h.hi,mul_pos h.k (show 0<1+q by linarith only [h.lo])]
theorem cap:(1-q)*b r<a r:=by
  apply lt_of_mul_lt_mul_left _ (mul_pos (neg_pos.mpr h.hi) (sq_pos_of_pos (sub_pos.mpr h.zone))).le
  nlinarith only [h.gain,mul_pos h.k h.turn,mul_lt_mul_of_pos_right h.lead h.mode]
theorem bottom:b r<a r:=by linarith only [h.cap,mul_nonpos_of_nonpos_of_nonneg h.hi.le h.zero]
theorem key:K r*L q C<a r:=by
  have h₁:=mul_le_mul_of_nonneg_left h.toll h.k.le
  have h₂:=mul_lt_mul_of_pos_right h.lead h.mode
  have h₃:=mul_pos (show 0<1+q by linarith only [h.lo]) h.mode
  apply lt_of_mul_lt_mul_right _ (sq_nonneg (K r-1))
  nlinarith only [h₁,h₂,mul_nonneg (sq_nonneg (K r-1)) h₃.le]
theorem price:a r≤cost r:=le_mul_of_one_le_right h.base (one_le_pow₀ (by linarith only [h.three]))
end Area
end Chambers.Rock.Surge