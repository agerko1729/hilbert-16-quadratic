import LagoonRope261

/-! A collapsing secant would give a nonnegative first
    displacement on the normalized weak section. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon.Tank
variable {X:Tank} {c:Sec} {b:Bool}
namespace Rope
variable (h:X.Rope b c)
include h
theorem ranges:0<X.r b ∧ X.r b≤X.w ∧ 0≤X.i b ∧ X.i b≤X.w:=by
  have hu:=h.low.trans h.high
  have ht:0≤X.r b ∧ X.r b≤X.w ∧ 0≤X.i b ∧ X.i b≤X.w:=by
    cases b
    · exact ⟨h.u,hu.trans h.w,h.u.trans hu,h.w⟩
    exact ⟨h.u.trans hu,h.w,h.u,hu.trans h.w⟩
  refine ⟨lt_of_le_of_ne ht.1 ?_,ht.2⟩
  intro he
  have hr:=h.idx
  rw [←he] at hr
  linarith only [hr,sq_nonneg X.z]
theorem stable (hq:0<c.q) (hz:X.z≠0) (hs:X.ell c<0):X.r b≠1:=by
  intro hr
  have he:=h.idx
  have ht:=h.axis
  have hb:=h.upper
  have ha:=h.A
  simp only [hr,one_mul,sub_self,neg_zero,zero_mul,max_self] at he ht hb ha
  have hu:X.A c≤2:=by
    rcases mul_eq_zero.mp ht with hp|hp
    · have hp:=(mul_eq_zero.mp hp).resolve_left (mul_ne_zero hq.ne' (pow_ne_zero _ hz))
      rw [hp] at ha;linarith only [ha,hb]
    rw [hp] at ha
    have hi:X.i b-1≤0:=by linarith only [h.ranges.2.2.2,hp]
    linarith only [ha,mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hq.le (sq_nonneg X.z)) hi]
  have hm:X.ell c=X.d*(2-X.A c)*(1+X.z^2):=by
    unfold Tank.ell SecWeak.ell Tank.C Tank.A Tank.B
    rw [he];ring
  rw [hm] at hs
  exact hs.not_ge (mul_nonneg (mul_nonneg h.d (sub_nonneg.mpr hu)) (by positivity))
theorem distinct (hn:X.r b≠1):X.i b≠1 ∧ 1<X.w ∧ 0<X.sheet.ω:=by
  have hv:1-X.r b≠0:=sub_ne_zero.mpr hn.symm
  have ht:=h.axis.trans_ne hv
  obtain ⟨hi,hw⟩:=mul_ne_zero_iff.mp ht
  exact ⟨sub_ne_zero.mp (mul_ne_zero_iff.mp hi).2,lt_of_le_of_ne (h.high.trans h.w) (sub_ne_zero.mp hw).symm,
    lt_of_le_of_ne (Real.sqrt_nonneg _) (mul_ne_zero_iff.mp (h.rad.trans_ne hv)).2.symm⟩
theorem live (hn:X.r b≠1):(X.arm b).Live:=⟨h.ranges.1,hn,(h.distinct hn).2.2⟩
theorem lock (hn:X.r b≠1) (hp:c.P≠0):X.Lock b c:=by
  let e:=X.arm b
  have eq:e.q=c.q:=h.q
  have ep:e.P=c.P:=by unfold Sec.P;rw [eq]
  have hr:e.r=X.r b:=rfl
  have hz:e.α=X.z:=(div_eq_iff (h.distinct hn).2.2.ne').mpr h.rad.symm
  have he:e.d=X.d:=by
    unfold Sec.d
    rw [hz,eq,hr]
    exact (div_eq_iff h.ranges.1.ne').mpr h.rate.symm
  have hi:e.idx=X.L c:=by
    unfold Sec.idx Sec.m
    rw [hz,hr]
    field_simp [h.ranges.1.ne']
    linarith only [h.idx]
  have hk:e.κ=c.κ:=by rw [e.key,ep,he,hz,hi,Tank.L,mul_div_cancel₀ _ hp];ring
  have hj:e.I=c.I:=(div_eq_iff (by positivity)).mpr (by rw [he,hz,hk];exact h.index)
  exact ⟨⟨eq,hk,hj⟩,hz,he⟩
theorem roots (hk:X.Lock b c):(X.arm b).Roots (X.i b) X.w:=by
  unfold Sec.Roots
  rw [hk.fiber.1,hk.z,hk.d,show (X.arm b).r=X.r b from rfl]
  refine ⟨h.axis,?_⟩
  have he:X.sheet.B=1+c.q-c.q*(X.r b+X.i b+X.w):=by
    rw [←h.q];cases b <;>simp [Sheet.B,Tank.i,Tank.r,Tank.w]<;>ring
  rw [h.rate,he];ring
theorem separate (hq:0<c.q) (hn:X.r b≠1):X.r b<X.w:=by
  have hw:1<X.w:=(h.distinct hn).2.1
  refine lt_of_le_of_ne h.ranges.2.1 ?_
  intro e
  have hv:1<X.r b:=e.symm ▸ hw
  have hz:X.z<0:=neg_of_mul_neg_left (h.rad.trans_lt (sub_neg.mpr hv)) (h.distinct hn).2.2.le
  cases b
  · exact hv.not_ge h.low
  have hp:0<(1+2*c.q)*X.r true+X.sheet.B:=by
    change X.sheet.v=X.sheet.w at e
    change 0<(1+2*c.q)*X.sheet.v+X.sheet.B
    unfold Sheet.B
    rw [h.q,←e]
    linarith only [h.high,mul_nonneg hq.le (sub_nonneg.mpr h.low)]
  exact (h.rate.trans_lt (mul_neg_of_neg_of_pos hz hp)).not_ge (mul_nonneg h.d h.ranges.1.le)
theorem valid (hq:c.q∈Ioo 0 1) (hn:X.r b≠1) (hi:X.i b≠0) (hw:X.i b≠X.w):
    X.sheet.Valid ∧ X.sheet.Inner:=by
  have hp:=lt_of_le_of_ne h.ranges.2.2.1 hi.symm
  have hv:=lt_of_le_of_ne h.ranges.2.2.2 hw
  have hx: X.sheet.Inner ∧ X.sheet.v<X.w:=by
    cases b
    · exact ⟨⟨h.ranges.1,lt_of_le_of_ne h.low hn,lt_of_le_of_ne h.high (h.distinct hn).1.symm⟩,hv⟩
    exact ⟨⟨hp,lt_of_le_of_ne h.low (h.distinct hn).1,lt_of_le_of_ne h.high hn.symm⟩,h.separate hq.1 hn⟩
  exact ⟨hx.1.valid (h.q.symm ▸ hq) hx.2,hx.1⟩
theorem site (ha:X.sheet.Valid) (hi:X.sheet.Inner) (hs:X.sheet.σ 0≠0):X.chosen b:=by
  have hk:X.r b-X.i b≠0:=by cases b;exact sub_ne_zero.mpr ha.sorted.1.ne;exact sub_ne_zero.mpr ha.sorted.1.ne'
  exact (X.signs b).mpr ⟨ha,hi,lt_of_le_of_ne h.s (mul_ne_zero hk hs).symm⟩
end Rope
end Lagoon.Tank
end Chambers.Sct.Inlet
