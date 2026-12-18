import HighRatio261
import HighGrowth261
import HighLine261
import HighShift261

/-! A quantitative return exclusion as the conjugate pair
crosses into the positive ordinate half of the chart. -/
open Set
noncomputable section
namespace Chambers.Chart.Pair.Data
variable (a : Data)

theorem capped (h : a.Good) (hm : a.Margin) : Blocked a.F a.L := by
  intro K S₀ hc
  let q := Gain.capped a.rel (-a.W) a.h (a.rel_pos h hm.n) h.h
  have hv := a.upper_motion h hm.W.le hc
  apply hc.scale a.rectangular h.k (by rw [id6];norm_num) (fun _ hp => (a.branch h hp).1.le)
    q (fun p hp => (hv p hp).1)
  intro p hp he
  let x := Gain.Z p
  have hx : 0 < x := div_pos he (hv _ hp).1
  change 0 < q.c x*Gain.test a.F (q.c x) x-q.c' x*x*Gain.X a.F p
  rcases le_total (-a.W) x with hw|hw
  · have hg := Gain.uncapped (a.rel_pos h hm.n) h.h hw
    rw [show q.c x = a.rel from hg.1,show q.c' x = 0 from hg.2,zero_mul,zero_mul,sub_zero]
    exact mul_pos (a.rel_pos h hm.n) (a.large h hm hx hw)
  have hg := Gain.cap_mode (a.rel_pos h hm.n) h.h hw
  have he : (-a.W-x)^2+a.h = a.S (-x) := by unfold S;ring
  dsimp only at hg
  rw [he] at hg
  change q.c x*a.S (-x) = a.rel*a.h ∧ q.c' x*a.S (-x) = 2*(-a.W-x)*q.c x ∧ 0 ≤ q.c' x at hg
  apply sub_pos.mpr
  calc
    _ ≤ q.c' x*x*a.S (-x) := mul_le_mul_of_nonneg_left (hv p hp).2 (mul_nonneg hg.2.2 hx.le)
    _ = q.c x*(2*(-a.W-x)*x) := by rw [mul_right_comm,hg.2.1];ring
    _ < _ := mul_lt_mul_of_pos_left (a.small h hm hx hw hg.1) (q.pos x)

theorem nodeL (h : a.Good) (ht : 4*a.k*(a.A+a.B)*a.A*a.S (-a.A) ≤ a.d^2) :
    4*det a.F a.L ≤ tr a.F a.L^2 := by
  rw [a.detL h,a.trL h]
  have := h.A
  field_simp
  linarith only [ht]

theorem nodeR (h : a.Good) (ht : 4*a.k*(a.A+a.B)*a.B*a.S a.B ≤ a.D^2) :
    4*det a.F a.R ≤ tr a.F a.R^2 := by
  rw [a.detR h,a.trR h]
  have := h.B
  field_simp
  linarith only [ht]

theorem end_nodal (h : a.Good) (hl : 4*a.k*(a.A+a.B)*a.A*a.S (-a.A) ≤ a.d^2)
    (hr : 4*a.k*(a.A+a.B)*a.B*a.S a.B ≤ a.D^2) : Nonfocal a.F := by
  intro p hp;rcases a.all h hp with rfl|rfl
  · exact a.nodeL h hl
  exact a.nodeR h hr

end Chambers.Chart.Pair.Data
