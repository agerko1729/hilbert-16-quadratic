import OppBox261
import OppZeros261
open Set
noncomputable section
namespace Chambers.Opposite
open Chambers.Affine
open Chambers.Offset (form Raw)
open FourCycles (DoubleParams)
variable {p : DoubleParams} {y : ℝ}

namespace Box
variable (h : Box p) (R : Root p y)
include h R

theorem smallx : -3/10 < -g p/y ∧ -g p/y < 0 := by
  refine ⟨(lt_div_iff₀ R.pos).mpr ?_,div_neg_of_neg_of_pos (neg_neg_of_pos h.gpos) R.pos⟩
  linarith only [R.lo,h.ghi]

theorem largeC : p.C*y < -99/20 :=
  (by linarith only [mul_lt_mul_of_neg_left R.lo h.C,h.Chi])

theorem companion : 0 < det (cage p).p.make (side p y) := by
  let x := -g p/y
  obtain ⟨hx,hx'⟩ : -3/10 < x ∧ x < 0 := h.smallx R
  have hu : 2*p.q*x+y-(1+p.K)<1 := by rw [h.q]; linarith only [hx',R.hi,h.Klo]
  have hv : x+2*p.C*y+p.e < -7 := by linarith only [hx',h.largeC R,h.ehi]
  change 0 < det _ (x,y)
  simp [det,cage,Raw.make]
  nlinarith only [mul_lt_mul_of_neg_right hu hx',mul_lt_mul_of_pos_right hv R.pos,R.lo,hx]

theorem spin : Fence.Spin (cage p) (side p y) := by
  let x := -g p/y
  obtain ⟨hx,hx'⟩ : -3/10 < x ∧ x < 0 := h.smallx R
  change Fence.Spin (cage p) (x,y)
  refine ⟨hx',R.pos,R.zero,?_,?_,?_,?_,?_⟩
  · intro t
    let k := (1-2*p.q)*x-y+(1+p.K)
    have hk : -2 < k ∧ k < 2 := by
      unfold k; rw [h.q]; constructor <;> linarith only [hx,hx',h.Klo,h.Khi,R.lo,R.hi]
    have ha : -1 ≤ t^2+k*t := by
      nlinarith only [sq_nonneg (2*t+k),mul_pos (sub_pos.mpr hk.1) (sub_pos.mpr hk.2)]
    unfold k at ha
    simp only [Fence.curl,cage]
    nlinarith only [ha,mul_le_mul_of_nonneg_right R.lo.le (sq_nonneg t),hx',h.largeC R,h.ehi]
  · change 8*y+(cage p).l-x ≤ 10
    linarith only [R.hi,h.small.2,hx]
  · intro t
    simp only [Fence.lead,cage,h.q]
    nlinarith only [sq_nonneg (t-10),h.Chi]
  · intro t ht
    simp only [Fence.lead,cage,h.q] at ht ⊢
    nlinarith only [sq_nonneg (t-9),h.Chi,ht]
  intro t ht
  have hu : p.q*x-(1+p.K)<0 := by rw [h.q]; linarith only [h.Klo,hx']
  have hv : p.C*y+p.e<0 := by linarith only [h.ehi,h.largeC R]
  have hq : 0<p.q := by rw [h.q]; norm_num
  simp only [Fence.tilt,cage]
  nlinarith only [mul_pos (mul_pos hq R.pos) (pow_pos ht 3),
    mul_neg_of_neg_of_pos hu (pow_pos ht 2),mul_neg_of_neg_of_pos hv ht,
    mul_pos_of_neg_of_neg hx' h.C]

omit h R in
theorem det_eq (p : DoubleParams) (x : ℝ) :
    det (cage p).p.make (side p x) = det (form p) (mark p x) := by
  unfold side mark; rw [neg_div,side_det]

theorem free : ¬circuit (form p) := by
  apply circuit_free h.ready
  intro z hz
  rcases R.cage_marks hz with rfl|rfl
  · rw [det_eq]; exact h.baseDet
  exact h.companion R

theorem model : Fence.Model (cage p) (side p y) := by
  refine ⟨h.ready,R.pos,R.zero,h.companion R,?_,?_,(h.spin R).rota,(h.spin R).stop,?_⟩
  · unfold side; rw [neg_div,side_trace]; exact neg_pos.mpr R.negative
  · simp [Fence.Data.V,Fence.Data.rail,Single.X,Single.Y,side]
    change (-g p/y-8*y-(cage p).l)*y+1/8 < 0
    nlinarith only [mul_neg_of_neg_of_pos (h.smallx R).2 R.pos,mul_pos h.small.1 R.pos,R.lo]
  intro z hz he
  rcases R.cage_marks he with rfl|hu
  · exact (h.shape.opp.1.not_ge hz).elim
  exact hu

end Box
end Chambers.Opposite
