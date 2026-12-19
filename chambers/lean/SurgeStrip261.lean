import SurgeRoots261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Surge
open FourCycles (DoubleParams)
variable {p:DoubleParams} {q C:ℝ} {m:Plane} {r:Slice}
def tax (q:ℝ) (r:Slice) (y:ℝ):=(1+K r)*lift q/y-K r*q*(clock q/y)^2
namespace Area
variable (h:Area q C r) {y:ℝ}
include h
theorem revenue (hy:0<y):(chart q C r).R y=
    (K r-y)*(a r+(y-1)*(tax q r y-C))+(y-1)*b r:=by
  rw [R]
  have ht:=h.T
  have hu:1+q*2≠0:=by linarith only [h.lo]
  simp only [chart,e,j,lift,clock,tax]
  field_simp;ring
theorem floor (hy:0<y) (hk:y≤K r):C-L q C<tax q r y:=by
  have ha:0<lift q:=div_pos (by linarith only [h.lo]) (sq_pos_of_pos h.T)
  have hc:0<C:=Rock.cpos h.small
  have ht:C-L q C<lift q:=by
    unfold L
    nlinarith only [mul_neg_of_neg_of_pos h.hi hc,mul_pos (show 0<1+q by linarith only [h.lo]) ha]
  have hb:lift q<(1+K r)*lift q/y:=(lt_div_iff₀ hy).mpr (by nlinarith only [mul_le_mul_of_nonneg_right hk ha.le,ha])
  unfold tax
  linarith only [ht,hb,mul_nonpos_of_nonpos_of_nonneg (mul_neg_of_pos_of_neg h.k h.hi).le (sq_nonneg (clock q/y))]
theorem step (hy:1≤y) (hk:y<K r):0<(chart q C r).R y:=by
  have hg:=h.floor (zero_lt_one.trans_le hy) hk.le
  have he:0<a r+(y-1)*(tax q r y-C):=by
    nlinarith only [mul_le_mul_of_nonneg_left hg.le (sub_nonneg.mpr hy),h.left,h.key,mul_lt_mul_of_pos_right hk h.left]
  rw [h.revenue (zero_lt_one.trans_le hy)]
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hk) he) (mul_nonneg (sub_nonneg.mpr hy) h.zero)
theorem abscissa (hm:vel (F q C r) m=0):m.2≠0 ∧ m.1= -K r*clock q/m.2 ∧ (chart q C r).R m.2=0:=by
  rw [law] at hm
  have hr:Q q r m=0:=congrArg Prod.snd hm
  unfold Q at hr
  have hy:m.2≠0:=by intro he;rw [he,mul_zero,zero_add] at hr;exact (mul_pos h.k h.fast).ne' hr
  have hx:m.1= -K r*clock q/m.2:=(eq_div_iff hy).mpr (by linarith only [hr])
  refine ⟨hy,hx,?_⟩
  rw [R]
  simp only [chart,←hx]
  exact congrArg Prod.fst hm
theorem outside (hm:vel (F q C r) m=0) (hd:det (F q C r) m<0):m.2<1 ∨ K r<m.2:=by
  by_contra! he
  rcases he.2.eq_or_lt with hh|hh
  · have hp:=h.fixed hm hh
    have hb:=h.seat.mp (hp ▸ hm)
    exact (h.good hb).not_ge (hp ▸ hd.le)
  exact (h.step he.1 hh).ne' (h.abscissa hm).2.2
theorem cooling (hm:vel (F q C r) m=0) (hd:det (F q C r) m<0) (hy:0≤m.2):tr (F q C r) m<0:=by
  have hv:=hy.lt_of_ne (h.abscissa hm).1.symm
  rw [h.radial hm hv]
  apply div_neg_of_neg_of_pos _ hv
  apply neg_neg_of_pos
  rcases h.outside hm hd with hh|hh
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr hh) (sub_neg.mpr (hh.trans h.zone))
  exact mul_pos (sub_pos.mpr (h.zone.trans hh)) (sub_pos.mpr hh)
end Area
end Chambers.Rock.Surge