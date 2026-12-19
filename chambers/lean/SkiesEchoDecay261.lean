import SkiesEchoPositive261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wave.Echo
open Chambers.Affine Trine Wheel
variable {p C R:ℝ} {x y:Box}
def L' (p:ℝ) (x:Box):=(τ p*ν p x+3*Q p x)*L p x+β p x*(τ p+3*(k p*(c x-a x)-2)/(k p*a x*c x))
def size (p:ℝ) (x:Box):=V x/t p x^4
def size' (p:ℝ) (x:Box):= -2*size p x*(τ p*ν p x+3*Q p x)
namespace Force
variable (h:Force p x) {z:ℝ}
include h
theorem tilt (hz:b x≤z) (he:G x z=0):change p x z<0:=by
  have hb:=h.gap.trans_le hz
  have hh:0<hinge p x z:=by
    have hv:=mul_lt_mul_of_pos_right h.strong (mul_pos h.ap h.cp)
    have hu:=mul_le_mul_of_nonneg_left hz h.np'.le
    unfold ν at hu
    unfold hinge ν
    linarith only [hu,hv,mul_pos h.time h.gap]
  have hM:0≤M p x z:=mul_nonneg (sub_nonneg.mpr hz) hh.le
  have hD:0<M' p x z:=add_pos_of_pos_of_nonneg hh (mul_nonneg (sub_nonneg.mpr hz) h.np'.le)
  rw [change_eq,he,mul_zero]
  have hj:0<2*M p x z+z*M' p x z:=by linarith only [hM,mul_pos hb hD]
  linarith only [mul_pos (add_pos zero_lt_one hb) hj,mul_nonneg (mul_pos h.power hb).le hM]
theorem left:0<da p x:=div_pos (neg_pos.mpr (h.tilt h.outer.le (zeroA x))) (mul_pos h.ab h.ac)
theorem middle:db p x<0:=div_neg_of_neg_of_pos (h.tilt le_rfl (zeroB x)) (mul_pos h.ab h.bc)
theorem right:0<dc p x:=by
  have hh:Q p x<k p*c x:=by
    unfold Q T;linarith only [mul_pos h.kp h.ap,mul_pos h.kp h.time]
  have hj:hinge p x (-c x)<0:=by
    unfold hinge ν;linarith only [mul_lt_mul_of_pos_right hh (mul_pos h.ap h.cp),mul_pos h.time h.cp]
  have hz: -c x-b x<0:=by linarith only [h.cp,h.gap]
  have hm:0<M p x (-c x):=mul_pos_of_neg_of_neg hz hj
  have hv:M' p x (-c x)<0:=add_neg hj (mul_neg_of_neg_of_pos hz h.np')
  apply div_pos _ (mul_pos h.ac h.bc)
  rw [change_eq,zeroC,mul_zero]
  have hr:0<2*M p x (-c x)+ -c x*M' p x (-c x):=by linarith only [hm,mul_pos_of_neg_of_neg (neg_neg_of_pos h.cp) hv]
  linarith only [mul_pos (sub_pos.mpr h.side) hr,mul_pos (mul_pos h.power h.cp) hm]
theorem rise:0<L' p x:=by
  have ha:=mul_pos h.kp h.ap
  have hh:0<τ p+3*(k p*(c x-a x)-2)/(k p*a x*c x):=by
    apply pos_of_mul_pos_left _ (mul_pos ha h.cp).le
    rw [add_mul,div_mul_cancel₀ _ (mul_pos ha h.cp).ne']
    linarith only [mul_lt_mul_of_pos_right h.tp' (mul_pos ha h.cp),mul_lt_mul_of_pos_left h.side ha,h.kc]
  exact add_pos_of_nonneg_of_pos (mul_nonneg h.α.le h.sign) (mul_pos h.bp hh)
theorem shrinking:size' p x<0:=by
  have hh:0<size p x:=div_pos h.vp (pow_pos h.time _)
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hh) h.α
theorem rate:L' p x=dt p x*(p+S x/V x)+t p x*(S' p x*V x-S x*V' p x)/(V x)^2:=by
  unfold L' L dt S' V' δ I β ν Q T τ V S
  field_simp [h.kp.ne',h.ap.ne',h.gap.ne',h.cp.ne']
  unfold k;ring
end Force
end Chambers.Skies.Median.Coast.Wave.Echo