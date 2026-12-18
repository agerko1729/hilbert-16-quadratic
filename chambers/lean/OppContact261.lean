import OffsetTracks261
/-! On the opposite side of a weak focus the residue at the
negative damping root vanishes. The force difference at equal
height is then controlled by a single pole. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Opposite
open FourCycles (DoubleParams)
open Chambers.Line (Contact)
variable {p : DoubleParams} {x y l r s t : ℝ}

structure Shape (p : DoubleParams) extends Offset.Shape p where
  pos : 0 < p.k
  zero : p.V = 0

def P (p : DoubleParams) (y : ℝ) := p.S y
def E (p : DoubleParams) := -p.L/p.k
def J (p : DoubleParams) := p.U
def B (p : DoubleParams) (y : ℝ) := E p/J p+1/(y-1)

theorem Shape.incr (h : Shape p) : StrictMonoOn (P p) (Ioi 0) := by
  intro a ha b hb hh
  exact Real.rpow_lt_rpow ha.le hh h.pos

theorem Shape.profile (h : Shape p) (hj : J p ≠ 0) (hy : 0 < y) (hn : y ≠ 1) :
    -p.D y = p.γ*p.F y + J p*(P p y * B p y) := by
  rw [p.D_eq_offset h.opp hy.ne' hn (h.toShape.away hy).ne',h.zero,zero_div,sub_zero]
  unfold P B E J at *
  field_simp [h.pos.ne']
  ring

theorem level (c : Contact p l r) (h : Shape p) (hj : J p ≠ 0) :
    P p l * B p l = P p r * B p r := by
  have hh := congrArg Neg.neg c.value
  rw [h.profile hj c.lp c.lt.ne,h.profile hj (zero_lt_one.trans c.rt) c.rt.ne',c.level] at hh
  exact mul_left_cancel₀ hj (add_left_cancel hh)

theorem B_order (h₁ : l < 1) (h₂ : 1 < r) : B p l < E p / J p ∧ E p / J p < B p r := by
  have hm := one_div_neg.mpr (sub_neg.mpr h₁)
  have hr := one_div_pos.mpr (sub_pos.mpr h₂)
  unfold B; constructor <;> linarith

theorem lower (c : Contact p l r) (h : Shape p) (hj : J p ≠ 0) :
    B p r < 0 ∧ E p / J p < 0 := by
  have hp := h.incr c.lp (zero_lt_one.trans c.rt) (c.lt.trans c.rt)
  obtain ⟨h₁,h₂⟩ := B_order (p:=p) c.lt c.rt
  have he := level c h hj
  have ht : (P p r - P p l) * B p r < 0 := by
    linarith only [he,mul_pos ((show 0 < P p l from p.S_pos c.lp)) (sub_pos.mpr (h₁.trans h₂))]
  have hs := neg_of_mul_neg_right ht (sub_nonneg.mpr hp.le)
  exact ⟨hs,h₂.trans hs⟩

theorem B_anti (p : DoubleParams) (hst : s ≤ t) (hh : 0 < (t-1)*(s-1)) : B p t ≤ B p s := by
  have h₁ := right_ne_zero_of_mul hh.ne'
  have h₂ := left_ne_zero_of_mul hh.ne'
  have he : B p s - B p t = (t-s)/((t-1)*(s-1)) := by
    unfold B; field_simp; ring
  exact sub_nonneg.mp (he.symm ▸ div_nonneg (sub_nonneg.mpr hst) hh.le)

theorem tail (c : Contact p l r) (h : Shape p) (hj : J p ≠ 0)
    (ht : t ≤ l ∨ r ≤ t) : B p t < 0 := by
  obtain ⟨h₁,h₂⟩ := lower c h hj
  rcases ht with ht|ht
  · exact ((B_order (ht.trans_lt c.lt) c.rt).1).trans h₂
  exact (B_anti p ht (mul_pos (sub_pos.mpr (c.rt.trans_le ht)) (sub_pos.mpr c.rt))).trans_lt h₁

end Chambers.Opposite
