import OffsetTracks261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Fraction
open FourCycles (DoubleParams)
variable {p : DoubleParams} {x y t : ℝ}

def z (p : DoubleParams) (y : ℝ) := y/(y-p.K)
def inv (p : DoubleParams) (x : ℝ) := -p.K*x/(1-x)
def a (p : DoubleParams) := 1/(1-p.K)
def c (p : DoubleParams) := 1+p.k-a p
def H (p : DoubleParams) (x : ℝ) := p.F (inv p x)
def W (p : DoubleParams) (x : ℝ) := (1-p.K)/(-p.K)*p.S (inv p x)/(x^3*(1-x))

structure Shape (p : DoubleParams) extends Offset.Shape p where
  pos : 0 < p.k
  zero : p.U=0
  crit : p.L+p.V*p.b p.K 1=0
  residue : p.V ≠ 0
  floor : 2*(1+p.k) ≤ 5*a p
  mid : a p < c p
  bound : 4*c p ≤ 3-p.k

namespace Shape
variable (h : Shape p)
include h

theorem range (hy : 0 < y) : z p y ∈ Ioo 0 1 := by
  have ha := sub_pos.mpr (h.toShape.away hy)
  exact ⟨div_pos hy ha,(div_lt_one ha).mpr (by linarith [h.opp.1])⟩

theorem back (hy : 0 < y) : inv p (z p y) = y := by
  have hp := sub_pos.mpr (h.toShape.away hy)
  have hk := h.opp.1.ne
  unfold inv z
  field_simp; ring_nf; simp [hk]

theorem order (hx : 0 < x) (hxy : x < y) : z p x < z p y := by
  apply (div_lt_div_iff₀ (sub_pos.mpr (h.toShape.away hx)) (sub_pos.mpr (h.toShape.away (hx.trans hxy)))).mpr
  linarith only [mul_lt_mul_of_neg_right hxy h.opp.1]

theorem positive (hx : x ∈ Ioo 0 1) : 0 < inv p x :=
  div_pos (mul_pos (neg_pos.mpr h.opp.1) hx.1) (sub_pos.mpr hx.2)

theorem weight (hx : x ∈ Ioo 0 1) : 0 < W p x := by
  have hu := neg_pos.mpr h.opp.1
  have hv : 0 < 1-p.K := by linarith
  exact div_pos (mul_pos (div_pos hv hu) (p.S_pos (h.positive hx))) (mul_pos (pow_pos hx.1 _) (sub_pos.mpr hx.2))

omit h in
theorem dinv (hx : x < 1) : HasDerivAt (inv p) (-p.K/(1-x)^2) x := by
  have ht := (hasDerivAt_id' x)
  apply ((ht.const_mul (-p.K)).div (ht.const_sub 1) (sub_pos.mpr hx).ne').congr_deriv
  ring

theorem rate (hx : x ∈ Ioo 0 1) : HasDerivAt (H p) ((x-a p)*W p x) x := by
  apply ((p.F_deriv_offset h.opp (h.positive hx)).comp x (dinv hx.2)).congr_deriv
  have hn := h.opp.1.ne
  have hb : 0 < 1-p.K := by linarith [h.opp.1]
  have hu := hx.1.ne'
  have hv := (sub_pos.mpr hx.2).ne'
  unfold DoubleParams.Fd DoubleParams.A a W inv
  field_simp; ring

theorem dW (hx : x ∈ Ioo 0 1) : HasDerivAt (W p) (W p x*(p.k-3+4*x)/(x*(1-x))) x := by
  have ha := (p.S_deriv (h.positive hx)).comp x (dinv hx.2)
  have hb := hasDerivAt_id' x
  have hn := h.opp.1.ne
  have hu := hx.1.ne'
  have hv := (sub_pos.mpr hx.2).ne'
  have he : x^3*(1-x) ≠ 0 := mul_ne_zero (pow_ne_zero _ hu) hv
  apply ((ha.const_mul ((1-p.K)/(-p.K))).div ((hb.pow 3).mul (hb.const_sub 1)) he).congr_deriv
  dsimp [W,inv]
  field_simp; ring

theorem low : c p < 1 := by linarith only [h.pos,h.bound]

theorem decreases : StrictAntiOn (W p) (Ioc 0 (c p)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _) (fun _ ht =>
    (h.dW ⟨ht.1,ht.2.trans_lt h.low⟩).continuousAt.continuousWithinAt)
  rw [interior_Ioc]
  intro u hu
  have hv : u ∈ Ioo 0 1 := ⟨hu.1,hu.2.trans h.low⟩
  rw [(h.dW hv).deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (h.weight hv) (by linarith [h.bound,hu.2]))
    (mul_pos hv.1 (sub_pos.mpr hv.2))

end Shape
end Chambers.Fraction
