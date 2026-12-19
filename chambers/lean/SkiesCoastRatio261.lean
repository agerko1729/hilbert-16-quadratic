import SkiesCoastRow261
open Set
noncomputable section
namespace Chambers.Skies.Median.Pole.Shore
open Chambers.Affine Trine
variable {w:Data} {p:Pole w} (h:p.Shore)
def place (x:ℝ):Plane:=h.val (-x,1/x)
include h
theorem low_spot:h.place w.A=h.val w.p:=by rw [w.pole];rfl
theorem high_spot:h.place (-w.v)=h.val w.r:=by rw [w.mark];simp [place,neg_div]
theorem seat_spot:h.place w.B=h.val w.s:=by rw [w.seat];rfl
theorem stem_zeros:h.par.field.eval (h.place p.far)=0 ∧ h.par.field.eval (h.place p.near)=0:=by
  have ha:=h.zero h.h.zn.1
  have hr:=h.zero h.h.zn.2.2
  by_cases he:p.σ=1
  · simpa only [far,near,ite_eq_left he,h.low_spot,h.high_spot] using And.intro hr ha
  simpa only [far,near,ite_eq_right he,h.low_spot,h.high_spot] using And.intro ha hr
theorem stem_traces:h.par.field.trace (h.place p.far)<0 ∧ 0<h.par.field.trace (h.place p.near):=by
  obtain ⟨_,ha,hv⟩:=exclusive h.h h.ht
  have ht:=h.clock
  rcases p.hs with hs|hs
  · rw [hs,one_mul] at ht
    simp only [far,near,ite_eq_left hs,h.low_spot,h.high_spot,h.rate]
    exact ⟨div_neg_of_pos_of_neg hv ht, div_pos_of_neg_of_neg ha ht⟩
  have he:p.σ≠1:=by rw [hs];norm_num
  rw [hs,neg_one_mul,neg_lt_zero] at ht
  simp only [far,near,ite_eq_right he,h.low_spot,h.high_spot,h.rate]
  exact ⟨div_neg_of_neg_of_pos ha ht,div_pos hv ht⟩
theorem placed:(h.place p.far).2<(h.val w.s).2 ∧ (h.val w.s).2<(h.place p.near).2 ∧ (h.place p.near).2<0:=by
  obtain ⟨_,ha,hb,hc,_⟩:=h.order
  simp only [←h.seat_spot,place,h.height]
  exact ⟨div_lt_div_of_pos_right ha h.ray.hs,div_lt_div_of_pos_right hb h.ray.hs,div_neg_of_neg_of_pos hc h.ray.hs⟩
theorem ratio:(h.place p.far).2< -1 ∧ -1<(h.place p.near).2:=by
  obtain ⟨ha,hb,hc⟩:=h.placed
  obtain ⟨u,hu,he⟩:=Coast.damping h.regular h.stem_zeros.1 ((ha.trans hb).trans hc)
  obtain ⟨v,hv,hf⟩:=Coast.damping h.regular h.stem_zeros.2 hc
  have hi:=neg_of_mul_neg_right (he.symm.trans_lt h.stem_traces.1) hu.le
  have hj:=pos_of_mul_pos_right (h.stem_traces.2.trans_eq hf) hv.le
  constructor <;>linarith only [hi,hj]
def row:Coast.Row h.par:=
  ⟨_,_,_,_,h.ratio.1,h.placed.1,h.placed.2.1,h.ratio.2,h.placed.2.2,h.top,
    (Coast.axis h.regular h.stem_zeros.1).2.2.1,(Coast.axis h.regular (h.zero (saddle_zero h.h))).2.2.1,
    (Coast.axis h.regular h.stem_zeros.2).2.2.1,(Coast.axis h.regular (h.zero h.h.zn.2.1)).2.2.1⟩
theorem beta:∃s>0,h.par.β=s*(-p.σ*tr w.f w.s):=by
  obtain ⟨u,hu,he⟩:=Coast.damping h.regular (h.zero (saddle_zero h.h)) (h.placed.2.1.trans h.placed.2.2)
  obtain ⟨v,hv,hf⟩:=h.row.β h.head h.Cneg
  rw [h.rate] at he
  have hn:=right_ne_zero_of_mul h.clock.ne
  have hs:=left_ne_zero_of_mul h.clock.ne
  refine ⟨v/(u*(-(p.σ*h.T))),div_pos hv (mul_pos hu (neg_pos.mpr h.clock)),?_⟩
  rw [hf]
  change v*((h.val w.s).2+1)=_
  field_simp at he ⊢
  linear_combination -he
end Chambers.Skies.Median.Pole.Shore