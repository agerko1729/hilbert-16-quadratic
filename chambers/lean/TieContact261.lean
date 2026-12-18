import OffsetTracks261

/-! Equal angular indices put the partial fraction remainder
on the surface L=0. At a contact the residue is negative
relative to its pole coefficient on both wings. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Tie
open FourCycles (DoubleParams)
open Chambers.Line (Contact)
variable {p : DoubleParams} {x y l r s t : ℝ}

structure Shape (p : DoubleParams) extends Offset.Shape p where
  neg : p.q < 0
  zero : p.L = 0

def P (p : DoubleParams) (y : ℝ) := p.S y / (y-p.K)
def Rd (p : DoubleParams) (y : ℝ) := (-p.q*y-p.k*p.K)*p.S y/(y*(y-p.K)^2)
def E (p : DoubleParams) := p.U+p.V
def J (p : DoubleParams) := -p.R 1
def B (p : DoubleParams) (y : ℝ) := E p/J p+1/(y-1)

theorem Shape.Ppos (h : Shape p) (hy : 0 < y) : 0 < P p y :=
  div_pos (p.S_pos hy) (sub_pos.mpr (h.toShape.away hy))

theorem Shape.Rpos (h : Shape p) (hy : 0 < y) : 0 < Rd p y := by
  have hk : 0 < p.k := by unfold DoubleParams.k; linarith [h.neg]
  have hp : 0 < -p.q*y-p.k*p.K :=
    sub_pos.mpr ((mul_neg_of_pos_of_neg hk h.opp.1).trans (mul_pos (neg_pos.mpr h.neg) hy))
  exact div_pos (mul_pos hp (p.S_pos hy)) (mul_pos hy (sq_pos_of_pos (sub_pos.mpr (h.toShape.away hy))))

theorem Shape.Pd (h : Shape p) (hy : 0 < y) : HasDerivAt (P p) (Rd p y) y := by
  have hn := (sub_pos.mpr (h.toShape.away hy)).ne'
  apply ((p.S_deriv hy).div ((hasDerivAt_id' y).sub_const p.K) hn).congr_deriv
  unfold Rd; field_simp
  unfold DoubleParams.k; ring

theorem Shape.incr (h : Shape p) : StrictMonoOn (P p) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _) (fun _ hy => (h.Pd hy).continuousAt.continuousWithinAt)
  rw [interior_Ioi]
  intro y hy
  rw [(h.Pd hy).deriv]
  exact h.Rpos hy

theorem Shape.profile (h : Shape p) (hj : J p ≠ 0) (hy : 0 < y) (hn : y ≠ 1) :
    -p.D y = p.γ*p.F y + J p*(P p y * B p y) := by
  have hg := (h.toShape.away hy).ne'
  have he : J p = p.U*(1-p.K) := by
    have hk : p.K-1 ≠ 0 := by linarith [h.opp.1]
    unfold J DoubleParams.U; field_simp; ring
  rw [p.D_eq_offset h.opp hy.ne' hn hg,h.zero,zero_div]
  unfold P B E
  field_simp
  rw [he]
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
    linarith only [he,mul_pos (h.Ppos c.lp) (sub_pos.mpr (h₁.trans h₂))]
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

end Chambers.Tie
