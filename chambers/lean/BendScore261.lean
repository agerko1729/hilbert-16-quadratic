import SpokeBirth261

/-! The first Hopf coefficient in source convention has the
    opposite sign to the split-well score. -/
open Set
noncomputable section
namespace Chambers.Flank.Well
open Chambers.Affine
variable (v : Well)
def seed := v.A-v.T
def testScore := 1+v.p+1/(v.a-1)-1/(1+v.b)-1/(1+v.c)
def score := (v.T-2*v.A)*v.testScore-v.A
def measure := (v.a-1)*(1+v.b)*(1+v.c)*(1+v.b+v.p*(v.a-1)*(1+v.c))
variable {v}
theorem Base.mass (h : v.Base) : 0<v.measure := by
  unfold measure
  have hp := h.pos
  have ha := sub_pos.mpr h.right
  have hb := h.left
  have hc := hb.trans h.lower
  positivity
theorem Base.balance (h : v.Base) : (v.twin v.seed).criterion*v.sideGap = -v.score*v.measure := by
  have ha := (sub_pos.mpr h.right).ne'
  have hb := (add_pos zero_lt_one h.left).ne'
  have hc := (add_pos zero_lt_one (h.left.trans h.lower)).ne'
  have hn := h.sideGap.ne'
  have hs := h.step.ne'
  have hp := h.left.ne'
  simp only [Twin.Pair.criterion,twin,score,testScore,measure,sub_sub_cancel]
  field_simp
  unfold Well.step
  field_simp
  rcases (unit_iff _).mp h.unit with hg|hg <;>
    simp [tail,Well.sideGap,seed,T,A,hg] <;>ring
theorem Base.focal (h : v.Base) : (v.twin v.seed).quantity<0 ↔ 0<v.score := by
  rw [←Twin.Pair.negative_iff (h.twin_good _)]
  constructor
  · intro hn
    have he := mul_neg_of_neg_of_pos hn h.sideGap
    rw [h.balance] at he
    exact neg_neg_iff_pos.mp (neg_of_mul_neg_left he h.mass.le)
  intro hp
  have he := mul_neg_of_neg_of_pos (neg_neg_of_pos hp) h.mass
  rw [←h.balance] at he
  exact neg_of_mul_neg_left he h.sideGap.le

structure Prime (v : Well) : Prop extends v.Base where
  gap : v.seed^2<v.width
  sign : v.seed<0
  saddle : tr (v.F v.seed) (v.pole v.a)<0
  merit : 0<v.score

theorem seed_shift (v : Well) : v.shiftTime v.seed=0 := sub_self _
def Prime.route (h : v.Prime) := Route h.toBase h.gap

theorem Prime.works (h : v.Prime) : h.route.Works := by
  have he := h.toBase.active h.gap
  have hv := h.toBase.seat_trace h.gap
  rw [seed_shift] at he hv
  exact (h.toBase.twin_rail h.gap).weak_works (h.toBase.twin_one h.gap) (h.toBase.favourable h.gap h.sign)
    (h.toBase.focal.mpr h.merit) he (by rw [hv];exact (neg_pos.mpr h.saddle).le)
end Chambers.Flank.Well