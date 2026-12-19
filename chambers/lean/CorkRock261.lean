import CorkStay261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet.Bow.Rise
variable {a b:Sheet} (h:Rise a b)
include h
theorem loose (hs:A a+a.v<0) (hq:a.q≤1/3) (hb:2≤A b) (hk:R a*M a<L a*D a): R b*M b<L b*D b:=by
  let d:=b.w-a.w
  let e:=A a-A b
  let r:=a.u*a.v
  have hd:0<d:=sub_pos.mpr h.w
  have he:0<e:=h.dec
  have hf:e≤d/5:=by
    have hh:=h.falls (r:=1/5) (by unfold P;linarith only [hq])
    dsimp [e,d];linarith only [hh]
  have hv:=h.lo.good.sorted.1
  have hu:-a.u>2:=by linarith only [h.dec,hv,hs,hb]
  have hz:-a.v>2:=by linarith only [h.dec,hs,hb]
  have hr:0<r:=mul_pos_of_neg_of_neg h.lo.un h.lo.split.1
  have hi:-a.u-a.v≤r:=by unfold r;linarith only [hu,hz,mul_pos (sub_pos.mpr hu) (sub_pos.mpr hz)]
  have hj:A a+A b≤r:=by linarith only [h.dec,hs,hv,hi]
  have hM:M b-M a≤(d/5)*r:=calc
    _=e*(-a.u-a.v-A a-A b):=by unfold e M;rw [h.v,h.u];ring
    _≤e*r:=mul_le_mul_of_nonneg_left (by linarith only [hi,pos h.lo,pos h.hi]) he.le
    _≤_:=mul_le_mul_of_nonneg_right hf hr.le
  have idR (c:Sheet) (hc:c.Side):R c*(1+A c)=A c+c.w:=div_mul_cancel₀ _ (add_pos one_pos (pos hc)).ne'
  have hR:R b-R a≤d/3:=by
    apply (mul_le_mul_iff_of_pos_right (add_pos one_pos (pos h.hi))).mp
    have hk:(R b-R a)*(1+A b)=d-e*(1-R a):=by unfold d e;linear_combination idR b h.hi - idR a h.lo
    rw [hk];linarith only [mul_pos he (sub_pos.mpr (rate h.lo).2),mul_nonneg hd.le (sub_nonneg.mpr hb)]
  have hD:d*r/2≤D b-D a:=by
    have hx:Q a*e*(A a+A b)≤2*(d/5)*r:=mul_le_mul (mul_le_mul (large h.lo hq).2 hf he.le (by norm_num)) hj (add_pos (pos h.lo) (pos h.hi)).le (by positivity)
    have hh:D b-D a=d*r-Q a*e*(A a+A b):=by unfold D d r e Q;rw [h.q,h.u,h.v];ring
    rw [hh];linarith only [hx,mul_pos hd hr]
  have hT:R b*M b-R a*M a<d*r:=by
    have hy:=mul_le_mul_of_nonneg_left hM (rate h.hi).1.le
    have ht:=mul_le_mul_of_nonneg_right hR (side_sign h.lo hs).1.le
    have hu:=mul_pos (sub_pos.mpr (rate h.hi).2) (mul_pos hd hr)
    have hv:=mul_pos hd (sub_pos.mpr (show M a<r from (side_sign h.lo hs).2))
    linarith only [hy,ht,hu,hv,mul_pos hd hr]
  rw [show L b=L a by simp [L,h.q]]
  have hp:=mul_le_mul (large h.lo hq).1.le hD (half_pos (mul_pos hd hr)).le (by linarith only [(large h.lo hq).1])
  linarith only [hk,hT,hp]
theorem secure (hs:A a+a.v<0) (ha:safe a):safe b:=by
  rcases lt_or_ge (1/3) a.q with hq|hq
  · left;rw [h.q];exact hq
  have he:=equal h.hi
  rw [show b.P=a.P by simp [P,h.q]] at he
  right
  rcases ha with hx|hx|hx
  · exact (hx.not_ge hq).elim
  · left;rw [h.q];linarith only [equal h.lo,he,hx,mul_pos h.dec h.lo.good.leading]
  rcases lt_or_ge (A b) 2 with hb|hb
  · left;rw [h.q]
    have hk:=mul_pos (sub_pos.mpr hb) h.lo.good.leading
    unfold P at he hk
    linarith only [he,hq,hk]
  exact .inr (h.loose hs hq hb hx)
theorem stays (ha:aboard a):aboard b:=
  ⟨h.hi,h.restrict ha.2.1,h.fine ha.2.2.1,h.secure ha.2.1 ha.2.2.2⟩
end Sheet.Bow.Rise
end Chambers.Sct.Inlet
