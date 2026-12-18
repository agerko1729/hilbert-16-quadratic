import OppPolynomial261
open Set
noncomputable section
namespace Chambers.Opposite
open Chambers.Affine
open Chambers.Offset (form Raw)
open FourCycles (DoubleParams)
variable {p : DoubleParams}

structure Box (p : DoubleParams) : Prop extends Test p where
  q : p.q=19/20
  Klo : -3/4<p.K
  Khi : p.K< -7/10
  Chi : p.C < -99/20
  ehi : p.e < 2
  ghi : g p < 3/10
  Aneg : (cage p).C < 0
  disc : (cage p).B^2 < 4*(cage p).C*(cage p).A
  drift : 0 < (cage p).drift
  baseDet : 0 < det (form p) (mark p p.K)

namespace Box
variable (h : Box p)
include h

theorem small : 0 < (cage p).l ∧ (cage p).l < 1/2 := by
  norm_num [cage,h.q,div_eq_mul_inv]
  constructor <;> linarith only [h.Klo,h.Khi]

theorem pole (x y : ℝ) (hy : 0<y) (hx : x ≤ 8*y) :
    ang (cage p).p.make (x,y) ≠ 0 := by
  have ha : 0 < (1-p.q)*x^2-x*y-p.C*y^2 := by
    rw [h.q]
    nlinarith only [mul_lt_mul_of_pos_right h.Chi (sq_pos_of_pos hy),
      mul_le_mul_of_nonneg_right hx hy.le,sq_nonneg (x-8*y)]
  have hb := mul_pos hy ha
  simp [ang,hom,cage,Raw.make]
  linarith only [hb]

theorem ready : (cage p).Ready := by
  refine ⟨?_,?_,h.gpos,by norm_num [cage],h.drift,?_,?_,h.pole⟩
  · norm_num [cage,h.q]
  · norm_num [cage,h.q]
  · simp only [cage,h.q]; ring
  intro y w hy
  let r := cage p
  have he : r.B^2*y^2 < (4*r.C*r.A)*y^2 := mul_lt_mul_of_pos_right h.disc (sq_pos_of_ne_zero hy)
  have hz : 0 < 4*r.C * r.form y w := by
    unfold Fence.Data.form
    nlinarith only [he,sq_nonneg (2*r.C*w+r.B*y)]
  exact neg_of_mul_pos_right hz (by have ha : r.C<0 := h.Aneg; linarith)

end Box
end Chambers.Opposite