import LineMatch261
open Set
noncomputable section
namespace Chambers.Line
open FourCycles (DoubleParams)
open FourCycles.DoubleParams (Graph)
variable {p : DoubleParams} {m : ℝ} {g : Graph p m}

def N (p : DoubleParams) (m : ℝ) := -p.e/p.C-m
def a (p : DoubleParams) := p.k/p.q

structure Outer (g : Graph p m) extends Shape p where
  root : p.R m = 0
  high : 0 < G p

theorem Shape.Jsign (h : Shape p) (g : Graph p m) :
    (m < 1 → 0 < J p) ∧ (1 < m → J p < 0) := by
  have he : J p = -p.R 1 := by rw [h.R]; simp [J]
  obtain ⟨ha,hb⟩ := h.cross g
  rw [he]
  exact ⟨fun ht => neg_pos.mpr (g.above _ ⟨ht,hb.le⟩),
    fun ht => neg_neg_of_pos (g.below _ ⟨ha.le,ht⟩)⟩

namespace Outer
variable (h : Outer g)
include h

theorem factor (y : ℝ) : p.R y = p.C*(y-m)*(y-N p m) := by
  have he := h.root
  rw [h.toShape.R] at he ⊢
  unfold N
  field_simp [h.c]
  linear_combination he

theorem Es : E p = p.C*(m+N p m-1+a p) ∧ E p-J p = p.C*(m*N p m+a p) := by
  have hh := h.factor 0
  rw [h.toShape.R] at hh
  have he : p.j=p.C*m*N p m := by linarith only [hh]
  constructor
  · unfold E a N
    field_simp [h.c,h.q]; ring
  unfold E J a
  rw [he]
  ring

theorem ordering :
    (p.q < 1 → p.C < 0 ∧ N p m < g.l) ∧ (1 < p.q → 0 < p.C ∧ g.h < N p m) := by
  have h₁ := g.below _ ⟨le_rfl,g.mark.1⟩
  have h₂ := g.above _ ⟨g.mark.2,le_rfl⟩
  rw [h.factor] at h₁ h₂
  have hg : 0 < -p.C * (1-p.q) := h.high
  constructor
  · intro hq
    have hc := neg_pos.mp (pos_of_mul_pos_left hg (sub_nonneg.mpr hq.le))
    exact ⟨hc,sub_pos.mp (pos_of_mul_pos_right h₁
      (mul_pos_of_neg_of_neg hc (sub_neg.mpr g.mark.1)).le)⟩
  intro hq
  have hc := neg_neg_iff_pos.mp (neg_of_mul_pos_left hg (sub_nonpos.mpr hq.le))
  exact ⟨hc,sub_neg.mp (neg_of_mul_neg_right h₂ (mul_pos hc (sub_pos.mpr g.mark.2)).le)⟩

theorem positive (hm : m<1) : 0 < p.q := by
  obtain ⟨w⟩ := h.toShape.wings g
  obtain ⟨l,r,hh⟩ := w.touches h.toShape
  have hj := (h.toShape.Jsign g).1 hm
  rcases lt_or_gt_of_ne h.q with hn|hn
  · obtain ⟨hc,hr⟩ := h.ordering.1 (hn.trans zero_lt_one)
    have he := (hh.neg h.toShape hj.ne' hn).2
    have ha : a p < -1 := (div_lt_iff_of_neg hn).mpr (by unfold DoubleParams.k; linarith)
    have ht : 0 < E p := by
      rw [h.Es.1]
      exact mul_pos_of_neg_of_neg hc (by linarith [g.mark.1])
    exact (he.not_gt (div_pos ht hj)).elim
  exact hn

theorem below (hm : 1<m) : p.q < 1 := by
  obtain ⟨w⟩ := h.toShape.wings g
  obtain ⟨l,r,hh⟩ := w.touches h.toShape
  have hj := (h.toShape.Jsign g).2 hm
  rcases lt_or_gt_of_ne (sub_ne_zero.mp h.k) with hn|hn
  · have hp := zero_lt_one.trans hn
    obtain ⟨hc,hr⟩ := h.ordering.2 hn
    have he := (lt_div_iff_of_neg hj).mp (hh.pos h.toShape hj.ne hp).2
    have ha : -1 < a p := (lt_div_iff₀ hp).mpr (by unfold DoubleParams.k; linarith)
    have ht : 0 < E p-J p := by
      rw [h.Es.2]
      apply mul_pos hc
      have hh := (hm.trans g.mark.2).trans hr
      nlinarith [mul_pos (sub_pos.mpr hm) (sub_pos.mpr hh)]
    linarith
  exact hn

theorem location (hq : 0 < p.q) (hk : p.q < 1) :
    (m<1 → N p m+a p < 0) ∧ (1<m → 0 < N p m+a p) := by
  obtain ⟨w⟩ := h.toShape.wings g
  obtain ⟨l,r,hh⟩ := w.touches h.toShape
  have hc := (h.ordering.1 hk).1
  have ha : 0 < a p := div_pos (sub_pos.mpr hk) hq
  have hp := g.lp.trans g.mark.1
  constructor
  · intro hm
    have hj := (h.toShape.Jsign g).1 hm
    have he := (lt_div_iff₀ hj).mp (hh.pos h.toShape hj.ne' hq).2
    have hv : 0 < p.C*(m*N p m+a p) := by rw [←h.Es.2]; linarith
    have hu := neg_of_mul_pos_right hv hc.le
    apply neg_of_mul_neg_right (a:=m) _ hp.le
    linarith only [hu,mul_lt_mul_of_pos_right hm ha]
  intro hm
  have hj := (h.toShape.Jsign g).2 hm
  have he := (lt_div_iff_of_neg hj).mp (hh.pos h.toShape hj.ne hq).2
  have hv : p.C*(m*N p m+a p) < 0 := by rw [←h.Es.2]; linarith
  have hu := pos_of_mul_neg_right hv hc.le
  apply pos_of_mul_pos_right (a:=m) _ hp.le
  linarith only [hu,mul_lt_mul_of_pos_right hm ha]

end Outer
end Chambers.Line
