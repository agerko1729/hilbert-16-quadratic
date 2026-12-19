import CorkBow261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet.Bow
variable {a b:Sheet}
def highWater (a:Sheet):=a.Side ∧ A a+a.v<0 ∧ 3/4<a.w
theorem signs (h:a.Side):0<a.sign ↔ 1/(1+A a)<a.V+a.q:=by
  rw [div_lt_iff₀ (add_pos one_pos (pos h)),sign,sub_pos]
  have he:a.Z=a.P*(1+A a):=by unfold Z;linarith only [equal h]
  rw [he,mul_assoc,mul_comm (1+A a)]
  simpa only [mul_one] using (mul_lt_mul_iff_of_pos_left h.good.leading : a.P*1<a.P*((a.V+a.q)*(1+A a))↔_)
theorem large (h:a.Side) (hq:a.q≤1/3):2<L a ∧ Q a≤2:=by
  constructor
  · unfold L;linarith only [hq]
  apply (div_le_iff₀ (sub_pos.mpr h.good.1.2)).mpr;linarith only [hq]
theorem highWater.enter (ha:highWater a):aboard a:=by
  obtain ⟨h,hs,hw⟩:=ha
  have hq:=h.good.1.1
  refine ⟨h,hs,(signs h).mpr ?_,?_⟩
  · have he:4<1/(1-a.w):=(lt_div_iff₀ (sub_pos.mpr h.split.2.2)).mpr (by linarith only [hw])
    have hf:1/(1+A a)<1:=(div_lt_one (add_pos one_pos (pos h))).mpr (by linarith only [pos h])
    unfold V
    linarith only [he,hf,hq,one_div_pos.mpr (sub_pos.mpr (h.un.trans one_pos)),one_div_pos.mpr (sub_pos.mpr (h.split.1.trans one_pos))]
  rcases lt_or_ge (1/3) a.q with hq|hq
  · left;exact hq
  right;right
  obtain ⟨hp,hh⟩:=side_sign h hs
  have he:a.u*a.v/2 < D a:=by
    unfold D; linarith only [mul_pos (show 0<a.w-1/2 by linarith only [hw]) (hp.trans hh),mul_nonneg (high h).le (sq_nonneg (A a))]
  linarith only [he,hh,mul_pos (sub_pos.mpr (rate h).2) hp,mul_pos (sub_pos.mpr (large h hq).1) ((half_pos (hp.trans hh)).trans he)]
structure Rise (a b:Sheet):Prop where
  lo:a.Side
  hi:b.Side
  q:b.q=a.q
  u:b.u=a.u
  v:b.v=a.v
  w:a.w<b.w
namespace Rise
variable (h:Rise a b)
include h
theorem form:(A a-A b)*a.P=a.q*(b.w-a.w):=by
  have hh:=equal h.hi
  rw [show b.P=a.P by simp [P,h.q],B,h.u,h.v,h.q] at hh
  have hk:=equal h.lo;unfold B at hk
  linear_combination hk-hh
theorem dec:0<A a-A b:=pos_of_mul_pos_left (h.form.symm ▸ mul_pos h.lo.good.1.1 (sub_pos.mpr h.w)) h.lo.good.leading.le
theorem falls {r:ℝ} (hr:a.q≤r*a.P):A a-A b≤r*(b.w-a.w):=by
  apply (mul_le_mul_iff_of_pos_right h.lo.good.leading).mp
  rw [h.form];linarith only [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr h.w.le)]
theorem restrict (ha:A a+a.v<0): A b+b.v<0:=by rw [h.v];linarith only [ha,h.dec]
theorem fine (hs:0<a.sign):0<b.sign:=by
  have ha:=pos h.lo;have hb:=pos h.hi
  have hu:=sub_pos.mpr h.lo.split.2.2;have hv:=sub_pos.mpr h.hi.split.2.2
  have hx:1/(1+A b)-1/(1+A a)≤A a-A b:=by
    rw [div_sub_div _ _ (by positivity) (by positivity),div_le_iff₀ (by positivity)]
    linarith only [mul_nonneg h.dec.le (show 0≤(1+A a)*(1+A b)-1 by linarith only [ha,hb,mul_pos ha hb])]
  have hy:b.w-a.w≤1/(1-b.w)-1/(1-a.w):=by
    rw [div_sub_div _ _ hv.ne' hu.ne',le_div_iff₀ (mul_pos hv hu)]
    linarith only [mul_nonneg (sub_nonneg.mpr h.w.le) (show 0≤1-(1-b.w)*(1-a.w) by linarith only [h.hi.split.2.1,mul_pos hv h.lo.split.2.1])]
  have hh:=h.falls (r:=1) (by unfold P;linarith only [h.lo.good.1.1])
  rw [signs h.lo,V] at hs
  rw [signs h.hi,V,h.q,h.u,h.v]
  linarith only [hs,hx,hy,hh]
end Rise
end Sheet.Bow
end Chambers.Sct.Inlet
