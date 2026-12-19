import PorticoPeak261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Hill
open Data (heat score a b c d model pose Tower H P R)
variable {A B W s r l:ℝ} {u z:Data}
def size (u:Data):=Real.sqrt ((b u)^2+4*(a u)^2)
def right (u:Data):=(size u-b u)/(2*a u)
def left (u:Data):= -1/right u
lemma side (ha:0<a u) (hs:score u=0):0<right u ∧ left u<0 ∧ Data.Split u (left u) (right u):=by
  have hd:0≤size u:=Real.sqrt_nonneg _
  have hh:(size u)^2=(b u)^2+4*(a u)^2:=Real.sq_sqrt (by positivity)
  have hi:b u<size u:=by nlinarith only [hd,hh,sq_pos_of_pos ha]
  have hr:0<right u:=div_pos (sub_pos.mpr hi) (by positivity)
  have hq:P u (right u)=0:=by
    have hj:2*a u*right u=size u-b u:=mul_div_cancel₀ _ (by positivity)
    apply mul_left_cancel₀ (show 4*a u≠0 by positivity)
    unfold score at hs;unfold P
    linear_combination hh+(2*a u*right u+b u+size u)*hj+4*a u*hs
  have hk:c u= -a u:=by unfold score at hs;linarith only [hs]
  have hl:Penn.other u (right u)=left u:=by unfold Penn.other left;rw [hk];field_simp
  exact ⟨hr,div_neg_of_neg_of_pos (by norm_num) hr,hl ▸ Penn.sides hq ha (hk.trans_lt (neg_neg_of_pos ha)) hr⟩
def border (u:Data):= -R u (right u)
lemma region (ha:0<a u) (hs:score u=0) (hh:heat u<0):Data.Open u ↔ 0<border u:=by
  obtain ⟨hr,hl,h⟩:=side ha hs
  have hm:R u (left u)*(right u)^2+R u (right u)= -heat u*(1+(right u)^2):=by
    rw [Data.heat_eq];unfold R left;field_simp;ring
  rw [h.criterion,border,neg_pos]
  refine ⟨fun h=>neg_of_mul_neg_right h.2 ha.le,fun h=>⟨mul_pos ha ?_,mul_neg_of_pos_of_neg ha h⟩⟩
  apply pos_of_mul_pos_left _ (sq_nonneg (right u))
  linarith only [hm,h,mul_pos (neg_pos.mpr hh) (show 0<1+(right u)^2 by positivity)]
def hot (u:Data):=sInf {t|H u t=0}
lemma minimal (h:Data.Three u x t y):hot u=x:=by
  apply IsLeast.csInf_eq
  refine ⟨(show H u x=0 by rw [h.poly];ring),fun r hr=>?_⟩
  rcases h.roots hr with rfl|rfl|rfl
  · exact le_rfl
  · exact h.1.le
  exact (h.1.trans h.2.1).le
lemma placement (h:Data.Three u x t y) (ha:0<a u) (hs:score u=0):x<left u ∧ left u<t:=by
  have hi:0<P u x:=pos_of_mul_pos_right h.2.2.2.1 ha.le
  have hj:P u t<0:=neg_of_mul_neg_right h.2.2.2.2.1 ha.le
  have hh:=(side ha hs).2.2
  rw [hh.factor] at hi hj
  have hl:left u<t:=by
    by_contra! h
    exact hj.not_ge (mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr h)) (sub_nonpos.mpr (h.trans hh.1.le)))
  have hr:t<right u:=sub_neg.mp (neg_of_mul_neg_right hj (mul_pos ha (sub_pos.mpr hl)).le)
  exact ⟨sub_neg.mp (neg_of_mul_neg_right (neg_of_mul_pos_left hi (sub_nonpos.mpr (h.1.trans hr).le)) ha.le),hl⟩
lemma hotter (h:Tower u):hot u<left u:=by
  obtain ⟨x,t,y,h'⟩:=h.base.three h.up.ne'
  rw [minimal h'];exact (placement h' h.up h.flat).1
lemma guide (h:Tower u) (hz:vel (model u) p=0) (hn:p≠0) (he:Hinge.Fair (model u) 0 p):
    p.1=hot u*p.2 ∧ 0<p.2:=by
  obtain ⟨x,t,y,hi⟩:=h.base.three h.up.ne'
  have hx:=pos_of_mul_pos_right hi.2.2.2.1 h.up.le
  have ht:=neg_of_mul_neg_right hi.2.2.2.2.1 h.up.le
  have hy:=pos_of_mul_pos_right hi.2.2.2.2.2 h.up.le
  obtain ⟨s,hk,rfl,_⟩:=Data.locate hz (fun hi=>hn (Data.no_flat h.up.ne' hz (Data.trace.trans hi)))
  have hh (z:ℝ) (hr:x<s) (hm:u=Data.radial (a u) s x z):False:=by
    have hs:=Data.pole h.base hk
    have hw:H u x=0:=by rw [hi.poly];ring
    have hb:=he _ (Data.stationary hw hx.ne') (Data.knots hr.ne hx.ne' hs) (Data.knot_ne hx.ne')
    have hv:=mul_pos (sq_pos_of_ne_zero (mul_ne_zero hs hx.ne')) hb
    rw [Data.edge hm hs hx.ne',show Data.signal u z=heat u by simp [heat,Data.signal,h.flat]] at hv
    exact hv.not_ge (mul_neg_of_pos_of_neg (mul_pos h.up (pow_pos (sub_pos.mpr hr) 3)) h.high).le
  rw [minimal hi]
  rcases hi.roots hk with rfl|rfl|rfl
  · exact ⟨by unfold Data.knot;ring,one_div_pos.mpr hx⟩
  · exact (hh y hi.1 (hi.2.2.1.trans (by unfold Data.radial;ext <;>dsimp <;>ring))).elim
  exact (hh t (hi.1.trans hi.2.1) (hi.2.2.1.trans (by unfold Data.radial;ext <;>dsimp <;>ring))).elim
lemma guides (h:Tower u) (hg:Guard (model u) K) (hk:Carrier (model u) K) (hq:p∈K) (hz:vel (model u) p=0):
    p.1=hot u*p.2 ∧ 0<p.2:=by
  have hi:Hinge.Aligned (model u) p:=by
    intro v hn hd
    have hh:=h.hearth.taut v hn hd
    rw [pivot] at hh
    exact Rotor.plane hn hd hg hk (right_ne_zero_of_mul (Rotor.side hn hd h.base).ne) hh hq
  exact guide h hz (hg.nonzero hq) (hi.fair (Data.home h.base) Data.rot.rot hz (hg.nonzero hq))
end Hill
end Chambers.Portico
