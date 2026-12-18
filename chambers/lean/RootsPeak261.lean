import RootsHigh261

/-! Increase the leading coefficient while retaining a feasible
nodal shear. The projected parameter domain is a half-space. -/
open Set
noncomputable section
namespace Chambers.FourRoots.Row
open Chambers.Affine Chart Duet.Hyper
variable (w : Row)

def A := (w.v-w.x)*(w.v+w.x-w.u-w.y)
def B := (w.v-w.x)*(w.v+w.x)
def D := 2*(Real.sqrt w.P+Real.sqrt w.R)
def room := 0 < w.v+w.x-w.u-w.y
def H := 1+(w.D+|w.B|)/w.A
def raise (t : ℝ) := {w with k := t}
def peak := w.raise (w.H^2)

theorem criterion : w.feasible ↔ w.D*Real.sqrt w.k ≤ w.A*w.k+w.B := by
  unfold feasible left right T D A B
  constructor <;> intro h <;> linarith only [h]

variable {w}
namespace Shape
variable (h : w.Shape) {t s : ℝ}
include h

theorem span : 0 < w.v-w.x := sub_pos.mpr (h.hx.trans h.h₄)
theorem posD : 0 < w.D :=
  mul_pos two_pos (add_pos (Real.sqrt_pos.mpr h.posP) (Real.sqrt_pos.mpr h.posR))
theorem posA (hr : w.room) : 0 < w.A := mul_pos h.span hr
theorem less : w.B < w.A := mul_lt_mul_of_pos_left (by linarith only [h.hu,h.h₃]) h.span

theorem raised (ht : 1 < t) : (w.raise t).Shape := ⟨ht,h.angle,h.h₁,h.h₂,h.h₃,h.h₄⟩

theorem space (hs : w.feasible) : w.room := by
  have ha : 0 < w.A := by
    by_contra! he
    exact (mul_pos h.posD (Real.sqrt_pos.mpr h.k)).not_ge
      ((w.criterion.mp hs).trans (add_nonpos (mul_nonpos_of_nonpos_of_nonneg he h.k.le) (h.less.le.trans he)))
  exact pos_of_mul_pos_right ha h.span.le

theorem ascending (hs : w.feasible) (ht : w.k ≤ t) : (w.raise t).feasible := by
  rw [criterion]
  change w.D*Real.sqrt t ≤ w.A*t+w.B
  let a := Real.sqrt w.k
  let b := Real.sqrt t
  have ha : 0 < a := Real.sqrt_pos.mpr h.k
  have hab : a ≤ b := Real.sqrt_le_sqrt ht
  have ha' : a^2 = w.k := Real.sq_sqrt h.k.le
  have hb' : b^2 = t := Real.sq_sqrt (h.k.le.trans ht)
  have hA := h.posA (h.space hs)
  have hu : w.B ≤ w.A*w.k := h.less.le.trans (le_mul_of_one_le_right hA.le h.high.le)
  have he : w.D*a ≤ w.A*a^2+w.B := by rw [ha']; exact w.criterion.mp hs
  have hh : w.D ≤ w.A*(a+b) := by
    apply le_of_mul_le_mul_right _ ha
    rw [←ha'] at hu
    linarith only [he,hu,mul_le_mul_of_nonneg_left hab (mul_nonneg hA.le ha.le)]
  change w.D*b ≤ _
  rw [←hb']
  linarith only [he,mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hab)]

theorem largeH (hr : w.room) : 1 < w.H := by
  exact lt_add_of_pos_right _ (div_pos (add_pos_of_pos_of_nonneg h.posD (abs_nonneg _)) (h.posA hr))

theorem climb (hr : w.room) : w.peak.Shape ∧ w.peak.feasible := by
  have ht := h.largeH hr
  have ht' := zero_lt_one.trans ht
  refine ⟨h.raised (by nlinarith only [ht]),?_⟩
  rw [criterion]
  change w.D*Real.sqrt (w.H^2) ≤ w.A*w.H^2+w.B
  rw [Real.sqrt_sq ht'.le]
  have he : w.D+|w.B| ≤ w.A*w.H := by
    unfold H; rw [mul_add,mul_div_cancel₀ _ (h.posA hr).ne']
    linarith only [h.posA hr]
  linarith only [mul_le_mul_of_nonneg_right he ht'.le,
    le_mul_of_one_le_right (abs_nonneg w.B) ht.le,neg_le_abs w.B]

end Shape
end Chambers.FourRoots.Row