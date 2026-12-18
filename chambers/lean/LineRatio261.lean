import LineOutside261

/-! Dilations of the exterior wing when the common affine
force has positive slope. -/
open Set
noncomputable section
namespace Chambers.Line
open FourCycles (DoubleParams)
open FourCycles.DoubleParams (Graph)
variable {p : DoubleParams} {m x y t s : ℝ} {g : Graph p m}

def away (m x y : ℝ) := (m<1 ∧ 1<x ∧ x≤y) ∨ (1<m ∧ x<1 ∧ y≤x)
def ratio (m x : ℝ) := (x-m)/(x-1)

theorem away_end (h : away m x y) : away m y y := by
  rcases h with ⟨hm,hx,hy⟩|⟨hm,hx,hy⟩
  · exact .inl ⟨hm,hx.trans_le hy,le_rfl⟩
  exact .inr ⟨hm,hy.trans_lt hx,le_rfl⟩

theorem away_ne (h : away m x y) : x ≠ 1 :=
  h.elim (fun hh => hh.2.1.ne') (fun hh => hh.2.1.ne)

theorem ratio_pos (h : away m x y) : 0 < ratio m x := by
  rcases h with ⟨hm,hx,_⟩|⟨hm,hx,_⟩
  · exact div_pos (sub_pos.mpr (hm.trans hx)) (sub_pos.mpr hx)
  exact div_pos_of_neg_of_neg (sub_neg.mpr (hx.trans hm)) (sub_neg.mpr hx)

theorem ratio_order (h : away m x y) : ratio m y ≤ ratio m x := by
  have ha := sub_ne_zero.mpr (away_ne h)
  have hb := sub_ne_zero.mpr (away_ne (away_end h))
  have he : ratio m x - ratio m y = (1-m)*(y-x)/((x-1)*(y-1)) := by
    unfold ratio; field_simp; ring
  apply sub_nonneg.mp
  rw [he]
  rcases h with ⟨hm,hx,hy⟩|⟨hm,hx,hy⟩
  · exact div_nonneg (mul_nonneg (sub_nonneg.mpr hm.le) (sub_nonneg.mpr hy))
      (mul_nonneg (sub_nonneg.mpr hx.le) (sub_nonneg.mpr (hx.le.trans hy)))
  exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hm.le) (sub_nonpos.mpr hy))
    (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx.le) (sub_nonpos.mpr (hy.trans hx.le)))

def U (p : DoubleParams) (m x : ℝ) := -p.C*(x-N p m)

namespace Outer
variable (h : Outer g)
include h

theorem Upos (hx : x ∈ Ioo g.l g.h) : 0 < U p m x := by
  rcases lt_or_gt_of_ne (sub_ne_zero.mp h.k) with hr|hl
  · obtain ⟨hc,hn⟩ := h.ordering.2 hr
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos hc) (sub_neg.mpr (hx.2.trans hn))
  obtain ⟨hc,hn⟩ := h.ordering.1 hl
  exact mul_pos (neg_pos.mpr hc) (sub_pos.mpr (hn.trans hx.1))

theorem reduce (hx : 0 < x) (hn : x ≠ 1) :
    -p.D x = P p x * U p m x * ratio m x := by
  rw [h.toShape.D hx hn,h.factor]
  unfold U ratio; ring

theorem force_pos (ht : away m x y) (hx : x ∈ Ioo g.l g.h) : 0 < -p.D x := by
  have hp := g.lp.trans hx.1
  rw [h.reduce hp (away_ne ht)]
  exact mul_pos (mul_pos (Ppos _ hp) (h.Upos hx)) (ratio_pos ht)

theorem simple (ht : away m x y) (hx : x ∈ Ioo g.l g.h) (hy : y ∈ Ioo g.l g.h)
    (hq : p.q < 0 ∨ 1 < p.q) : -p.D y ≤ -p.D x := by
  have hp := g.lp.trans hx.1
  have hv := g.lp.trans hy.1
  have hb : P p y ≤ P p x ∧ U p m y ≤ U p m x := by
    rcases ht with ⟨hm,_,hy⟩|⟨hm,_,hy⟩
    · have ha := h.positive hm
      have hc := (h.ordering.2 (hq.resolve_left ha.not_gt)).1
      exact ⟨(P_decr ha).antitoneOn hp hv hy,
        mul_le_mul_of_nonpos_left (sub_le_sub_right hy _) (neg_nonpos.mpr hc.le)⟩
    have ha := h.below hm
    have hc := (h.ordering.1 ha).1
    exact ⟨(P_incr (hq.resolve_right ha.not_gt)).monotoneOn hv hp hy,
      mul_le_mul_of_nonneg_left (sub_le_sub_right hy _) (neg_nonneg.mpr hc.le)⟩
  rw [h.reduce hv (away_ne (away_end ht)),h.reduce hp (away_ne ht)]
  exact mul_le_mul (mul_le_mul hb.1 hb.2 (h.Upos hy).le (Ppos p hp).le)
    (ratio_order ht) (ratio_pos (away_end ht)).le (mul_nonneg (Ppos p hp).le (h.Upos hx).le)

theorem scale (hx : 0 < x) (hn : x ≠ 1) (hq : 0 < p.q) (hk : p.q < 1) :
    -p.D x = p.k * ratio m x * (U p m x/(x+a p)) * p.F x := by
  have ha : 0 < a p := div_pos (sub_pos.mpr hk) hq
  have he : p.F x = P p x * (x+a p)/p.k := by
    rw [h.toShape.F hx]
    unfold a
    field_simp [h.k]
  rw [h.reduce hx hn,he]
  field_simp [h.k]

theorem increasing_den (ht : away m x y) (hx : 0 < x) (hy : 0 < y)
    (hq : 0 < p.q) (hk : p.q < 1) : U p m y/(y+a p) ≤ U p m x/(x+a p) := by
  have ha : 0 < a p := div_pos (sub_pos.mpr hk) hq
  have hc := (h.ordering.1 hk).1
  have hb : 0 ≤ (x-y)*(N p m+a p) := by
    rcases ht with ⟨hm,_,ht⟩|⟨hm,_,ht⟩
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ht) ((h.location hq hk).1 hm).le
    exact mul_nonneg (sub_nonneg.mpr ht) ((h.location hq hk).2 hm).le
  rw [div_le_div_iff₀ (add_pos hy ha) (add_pos hx ha)]
  unfold U
  linarith only [mul_nonneg (neg_nonneg.mpr hc.le) hb]

theorem quotient (ht : away m x y) (hx : x ∈ Ioo g.l g.h) (hy : y ∈ Ioo g.l g.h)
    (hs : 0 < s) (hst : s ≤ t) (he : p.F x = s+p.F 1) (hf : p.F y = t+p.F 1) :
    -p.D y / t ≤ -p.D x / s := by
  by_cases hc : p.q < 0 ∨ 1 < p.q
  · exact div_le_div₀ (h.force_pos ht hx).le (h.simple ht hx hy hc) hs hst
  push Not at hc
  have hq := hc.1.lt_of_ne h.q.symm
  have hk := hc.2.lt_of_ne (sub_ne_zero.mp h.k).symm
  have ha : 0 < a p := div_pos (sub_pos.mpr hk) hq
  have hz : 0 < p.k := sub_pos.mpr hk
  have hp := g.lp.trans hx.1
  have hv := g.lp.trans hy.1
  have hd : 0 < p.F 1 := by
    rw [h.toShape.F zero_lt_one]
    exact mul_pos (Ppos _ zero_lt_one) (add_pos (one_div_pos.mpr hz) (one_div_pos.mpr hq))
  have hrat : p.F y / t ≤ p.F x / s := by
    rw [he,hf,div_le_div_iff₀ (hs.trans_le hst) hs]
    linarith only [mul_nonneg (sub_nonneg.mpr hst) hd.le]
  have hn := mul_pos hz (ratio_pos ht)
  rw [h.scale hp (away_ne ht) hq hk,h.scale hv (away_ne (away_end ht)) hq hk,mul_div_assoc,mul_div_assoc]
  exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (ratio_order ht) hz.le)
    (h.increasing_den ht hp hv hq hk) (div_pos (h.Upos hy) (add_pos hv ha)).le hn.le)
    hrat (div_pos (hf.symm ▸ add_pos (hs.trans_le hst) hd) (hs.trans_le hst)).le
    (mul_pos hn (div_pos (h.Upos hx) (add_pos hp ha))).le

end Outer
end Chambers.Line
