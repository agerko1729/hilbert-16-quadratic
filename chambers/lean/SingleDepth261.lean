import SingleChannel261
open Set
noncomputable section
namespace Chambers.Flank.Hub
open Well
variable {g j x y a : ℝ}
def cap (j x : ℝ) := (j-2)^2*(1-x)^2/(4*j*x)
def test (j x y a : ℝ) := (y-x)*(1+(a-1)/(1+x*z j x y a))
theorem Fill.node_iff (h : Fill g j x y a) :
    4*(make g j x y a).indexN≤(make g j x y a).traceSeed (-(make g j x y a).b)^2 ↔
      test j x y a≤cap j x := by
  have hp := h.pos.ne'
  have hx := h.l.ne'
  have hz := h.z₀.ne'
  have ha := add_pos zero_lt_one (mul_pos h.l h.z₀)
  have hb := ha.ne'
  have he : (make g j x y a).traceSeed (-(make g j x y a).b)^2 - 4*(make g j x y a).indexN =
      (4*(1+x*z j x y a)^2/(j*x))*(cap j x-test j x y a) := by
    rw [h.wide.barrier]
    unfold Well.barrier
    rw [h.scalar,h.Aeq]
    unfold Well.step indexN cap test make
    rcases (unit_iff _).mp h.unit with hg|hg <;> dsimp <;> rw [hg] <;> field_simp <;>ring
  rw [←sub_nonneg,he,mul_nonneg_iff_of_pos_left (div_pos (mul_pos (by norm_num)
    (sq_pos_of_pos ha)) (mul_pos h.pos h.l)),sub_nonneg]

theorem Fill.safe (h : Fill g j x y a) (hs : (make g j x y a).Stream) : safe g j x y a := by
  rcases hs.below with ht|ht
  · left
    have hn := neg_neg_of_pos (mul_pos (h.l.trans h.r) h.z₀)
    rw [h.wide.flow (show -(make g j x y a).c≠0 from hn.ne),h.scalar] at ht
    have hu : 0<(- (make g j x y a).c-1)/(-(make g j x y a).c) := div_pos_of_neg_of_neg
      (by change -(y*z j x y a)-1<0;linarith only [hn]) hn
    have hz := pos_of_mul_pos_right ht hu.le
    have he : 0<((make g j x y a).A*z j x y a)*(y-1) := by
      change 0< -((make g j x y a).A*z j x y a)-(make g j x y a).A*(-(y*z j x y a)) at hz
      linarith only [hz]
    exact sub_neg.mp (neg_of_mul_pos_right he (mul_neg_of_neg_of_pos h.Aneg h.z₀).le)
  exact .inr ht
end Chambers.Flank.Hub