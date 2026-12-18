import BinestData261
import TestFirst261
import ClosedEvents261

/-! The boundary with one or two vanishing traces can be
adjoined to the sector with two occupied nests. -/
open Set
noncomputable section
namespace Chambers.Binest
open Chambers.Affine Wheel
namespace Data
def slope (w : Data) : ℝ := -w.q*w.P
structure Band (w : Data) (t : ℝ) : Prop where
  valid : w.Valid t
  l : Tests.Present (field (w.F t)) w.a
  r : Tests.Present (field (w.F t)) w.b

variable {w : Data} {t : ℝ}
theorem Valid.leaning (h : w.Valid t) : 0 < w.slope * Tests.Dual.direction (w.chart t) := by
  unfold Tests.Dual.direction slope
  change 0 < -w.q*w.P*(if w.q<0 then t else -t)
  rcases h.shape with h'|h'
  · rw [ite_eq_left h'.1,mul_assoc]
    exact mul_pos (neg_pos.mpr h'.1) h.orient
  rw [ite_eq_right h'.1.not_gt]
  linarith only [mul_pos h'.1 h.orient]

theorem Valid.slope_ne (h : w.Valid t) : w.slope ≠ 0 := left_ne_zero_of_mul h.leaning.ne'

namespace Band
variable (h : w.Band t)
include h

theorem dual : Tests.Dual (w.chart t) w.a w.b := by
  have he := h.valid.roots
  obtain ⟨a,b,_⟩ := w.poles he t
  obtain ⟨c,d,_⟩ := w.indices he t
  refine ⟨?_,?_,⟨a,c,h.l⟩,⟨b,d,h.r⟩,(w.sides he).1,(w.sides he).2⟩
  · change 0 < t*w.P*1
    rw [mul_one,mul_comm];exact h.valid.orient
  rcases h.valid.shape with hh|hh
  · exact .inl hh
  exact .inr ⟨hh.1,hh.2,pos_of_mul_pos_right (w.sign he) hh.1.le⟩

theorem signed : Tests.Signed (field (w.F t)) w.a w.slope ∧
    Tests.Signed (field (w.F t)) w.b (-w.slope) :=
  ⟨h.dual.signed.1.rescale h.valid.leaning,
    h.dual.signed.2.rescale (by rw [neg_mul_neg];exact h.valid.leaning)⟩

theorem traces : 0 ≤ w.slope*tr (w.F t) w.a ∧ 0 ≤ -w.slope*tr (w.F t) w.b := by
  have hh (p : Plane) (s : ℝ) (hp : Tests.Present (field (w.F t)) p)
      (ht : Tests.Signed (field (w.F t)) p s) : 0 ≤ s*tr (w.F t) p := by
    rw [←field_trace]
    rcases hp with hp|⟨G,hG,he⟩
    · simp [hp]
    exact (ht.2 _ hG he).1.le
  exact ⟨hh _ _ h.l h.signed.1,hh _ _ h.r h.signed.2⟩

theorem order : 0 ≤ w.slope*(t-w.left) ∧ 0 ≤ w.slope*(t-w.right) := by
  obtain ⟨a,b⟩ := h.traces
  rw [rateL _ h.valid.roots.A.ne',←mul_div_assoc] at a
  rw [rateR _ h.valid.roots.B.ne',←mul_div_assoc] at b
  constructor
  · simpa using (le_div_iff₀ h.valid.roots.A).mp a
  linarith only [(le_div_iff₀ h.valid.roots.B).mp b]

theorem regular (ha : tr (w.F t) w.a ≠ 0) (hb : tr (w.F t) w.b ≠ 0) : w.F t ∈ U := by
  obtain ⟨hi,hl⟩ := w.inf h.valid
  have hs := w.simple h.valid.roots t
  have hm (p : Plane) := w.marks h.valid.roots (t:=t) (p:=p)
  apply (regular_iff _).mpr
  rintro (⟨p,hp,hn|⟨hd,ht⟩⟩|hn|hn|hn)
  · exact hs p hp hn
  · rcases hm p hp hd with rfl|rfl
    · exact ha ht
    exact hb ht
  · exact hi hn
  · exact h.dual.no_neutral hm hn
  exact h.dual.no_circuit hs hi (show leadingTag (w.F t) ≠ 2 by simp [hl]) hm hn

theorem strong (ha : t ≠ w.left) (hb : t ≠ w.right) : w.F t ∈ U := by
  apply h.regular
  · rw [rateL _ h.valid.roots.A.ne'];exact div_ne_zero (sub_ne_zero.mpr ha) h.valid.roots.A.ne'
  rw [rateR _ h.valid.roots.B.ne'];exact div_ne_zero (sub_ne_zero.mpr hb.symm) h.valid.roots.B.ne'

end Band
end Data
end Chambers.Binest
