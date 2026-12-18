import BendLevels261
open Set
noncomputable section
namespace Chambers.Flank.Well
variable (v : Well)
def level := v.T/v.A-2
def slopeData : Slopes := ⟨1/v.p-1,(v.a-1)/v.level,v.b/(v.b+v.c)⟩
namespace Prime
variable {v} (h : v.Prime)
include h

theorem scaled : v.level*v.A=v.T-2*v.A := by
  unfold level;field_simp [h.polar.ne']
theorem positive : 0<v.level := by
  have hz : -1<v.level := by
    have hv := h.sign
    unfold seed at hv
    apply lt_of_mul_lt_mul_right _ h.polar.le
    rw [h.scaled];linarith only [hv]
  have hn : -1<v.testScore := by
    have ht (x : ℝ) (hx : 0<x) : 1/(1+x)<1 :=
      (div_lt_one (add_pos zero_lt_one hx)).mpr (lt_add_of_pos_right 1 hx)
    have hh := one_div_pos.mpr (sub_pos.mpr h.right)
    unfold testScore
    linarith only [ht v.b h.left,ht v.c (h.left.trans h.lower),hh,h.pos]
  have hs : 1<v.level*v.testScore := by
    apply lt_of_mul_lt_mul_right _ h.polar.le
    rw [mul_right_comm,h.scaled,one_mul]
    exact sub_pos.mp h.merit
  by_contra! hw
  linarith only [hz,hs,mul_le_mul_of_nonpos_left hn.le hw]

theorem below : v.level<v.a-1 := by
  have ha := zero_lt_one.trans h.right
  have he : tr (v.F v.seed) (v.pole v.a)*v.a= v.A*(v.a-1)*(v.level-(v.a-1)) := by
    rw [v.trace_at h.unit,seed]
    field_simp
    linear_combination -(v.a-1)*h.scaled
  have hc := mul_neg_of_neg_of_pos h.saddle ha
  rw [he] at hc
  exact sub_neg.mp (neg_of_mul_neg_right hc (mul_pos h.polar (sub_pos.mpr h.right)).le)

theorem slope_sum : v.slopeData.S v.level=v.b+v.c := by
  have ht := h.scaled
  unfold T A at ht
  unfold slopeData Slopes.S Slopes.k
  dsimp only
  field_simp [h.pos.ne',h.positive.ne']
  rcases (unit_iff _).mp h.unit with he|he <;>rw [he] at ht <;>nlinarith only [ht]

theorem sector : v.slopeData.Sector v.g := by
  let w := v.slopeData
  have hz : 1<w.u := (one_lt_div h.positive).mpr h.below
  have he : 0<v.b+v.c := add_pos h.left (h.left.trans h.lower)
  have hj : -1<w.j := by
    change -1<1/v.p-1
    linarith only [one_div_pos.mpr h.pos]
  have hk : 0<w.k := by
    have hm : 0<2*w.j+w.k*v.level := by change 0<v.slopeData.S v.level; rwa [h.slope_sum]
    rcases le_total 0 w.j with hh|hh
    · unfold Slopes.k;linarith only [hz,hh]
    exact pos_of_mul_pos_left (by linarith only [hm,hh]) h.positive.le
  refine ⟨h.unit,hj,?_,hz,hk,div_pos h.left he,?_⟩
  · change 0<(1/v.p-1-1)*v.g
    rw [show (1/v.p-1-1)*v.g=v.A/v.p by unfold A;field_simp [h.pos.ne'];ring]
    exact div_pos h.polar h.pos
  exact (div_lt_iff₀ he).mpr (by linarith only [h.lower])

theorem rebuild : v.slopeData.F v.g v.level=v := by
  have hh := (add_pos h.left (h.left.trans h.lower)).ne'
  unfold Slopes.F Slopes.b Slopes.c
  rw [h.slope_sum]
  change Well.mk (1/(1+(1/v.p-1))) (1+(v.a-1)/v.level*v.level)
    (v.b/(v.b+v.c)*(v.b+v.c)) ((1-v.b/(v.b+v.c))*(v.b+v.c)) v.g=v
  rw [show 1+(1/v.p-1)=1/v.p by ring,one_div_one_div,div_mul_cancel₀ _ h.positive.ne',
    div_mul_cancel₀ _ hh,sub_mul,one_mul,div_mul_cancel₀ _ hh,add_sub_cancel_left]
  simp
theorem clear : v.slopeData.Clear v.g v.level := by
  have hg := h.sector
  refine ⟨h.positive,h.slope_sum.symm ▸ add_pos h.left (h.left.trans h.lower),
      (hg.gap h.positive).mpr (by rw [h.rebuild];exact h.gap),?_⟩
  have he := hg.merit h.positive
  rw [h.rebuild] at he
  exact sub_pos.mp (pos_of_mul_pos_right (he ▸ h.merit) hg.amp.le)
end Prime
end Chambers.Flank.Well