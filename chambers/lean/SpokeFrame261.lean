import SpokePass261
import FlankMean261

/-! Direct formulas for the secant chart of a split well. The map
    in source time is orientation reversing. -/
open Set
noncomputable section
namespace Chambers.Flank.Well
open Chambers.Affine
variable (v : Well) (t : ℝ)

def step := (1+v.b)/(2*v.b)
def sideGap := v.a*v.c-v.b
def tail := v.p*v.b^2+v.g*t*v.b+v.p*v.a*v.b*v.c
def shiftTime := v.A-v.T-t
def twin : Twin.Pair where
  g := v.step*v.p*v.b*v.sideGap
  v := v.step
  ρ := 1-(v.a-1)*(1+v.c)/(v.sideGap*v.step)
  μ := -v.g*(v.tail t+v.a*v.b*v.c)/v.sideGap
  β := v.step*(v.A*v.b-t)
  c := v.step*(v.p*v.a*v.b*v.c-(1-v.p)*v.tail t)
def ear := (v.twin t).form (v.shiftTime t - (v.twin t).β)
def axes : Matrix2 := ((-v.g*v.b*v.step,v.step),(v.step*v.tail t,v.g*v.b*v.step))
def middle : Plane := (-v.g+v.g*v.b*v.step,1-v.step)

variable {v t}
theorem Base.step (h : v.Base) : 0<v.step :=
  div_pos (add_pos zero_lt_one h.left) (mul_pos (by norm_num) h.left)
theorem Base.step_eq (h : v.Base) : 2*v.b*v.step=1+v.b := by
  unfold Well.step;field_simp [h.left.ne']
theorem Base.sideGap (h : v.Base) : 0<v.sideGap :=
  sub_pos.mpr (h.lower.trans (lt_mul_of_one_lt_left (h.left.trans h.lower) h.right))
theorem Base.gapTail (h : v.Base) (he : t^2<v.width) : 0<v.tail t+v.b^2 := by
  have ha : 0<4*(1+v.p) := by linarith only [h.pos]
  have ht : 0<4*(1+v.p)*(v.tail t+v.b^2) := by
    have e : 4*(1+v.p)*(v.tail t+v.b^2)=(2*(1+v.p)*v.b+v.g*t)^2+(v.width-t^2) := by
      rcases (unit_iff _).mp h.unit with hg|hg <;> simp [tail,width,hg] <;> ring
    rw [e];exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sub_pos.mpr he)
  exact pos_of_mul_pos_right ht ha.le

theorem Base.back (h : v.Base) (he : t^2<v.width) : determinant (v.axes t)<0 := by
  have ht : determinant (v.axes t)= -(v.tail t+v.b^2)*v.step^2 := by
    rcases (unit_iff _).mp h.unit with hg|hg <;>simp [axes,determinant,wedge,hg] <;> ring
  rw [ht];exact mul_neg_of_neg_of_pos (neg_neg_of_pos (h.gapTail he)) (sq_pos_of_pos h.step)

theorem Base.ear_eq (h : v.Base) : v.ear t =
    ![0,0,v.step*v.p*v.b*v.sideGap-v.p*v.b*(v.a-1)*(1+v.c),0,
    -(v.step*v.p*v.b*v.sideGap), -v.g*v.step*v.p*v.b*(v.tail t+v.a*v.b*v.c),
    -v.step,0,v.shiftTime t-v.step*(v.A*v.b-t),v.step,v.step*(v.A*v.b-t),
    v.step*(v.p*v.a*v.b*v.c-(1-v.p)*v.tail t)] := by
  have ha := h.sideGap.ne'
  have hb := h.step.ne'
  funext i;fin_cases i <;>simp [ear,twin,Twin.Pair.form] <;> field_simp

theorem Base.sec_pair (h : v.Base) (he : t^2<v.width) :
    Pushes (v.axes t) v.middle (v.ear t) (-v.F t) := by
  refine ⟨(h.back he).ne,fun z => ?_⟩
  rw [h.ear_eq,F,v.terms h.unit]
  have hh := h.left.ne'
  rcases (unit_iff _).mp h.unit with hg|hg <;>
    ext <;> simp [pairH,hom,Offset.Raw.make,ext_apply,act,axes,middle,Well.sideGap,
      tail,shiftTime,Well.step,T,A,data,Binest.Data.E,Binest.Data.J,hg] <;> field_simp <;>ring

theorem Base.ear_base (_h : v.Base) : act (v.axes t) (1,0)+v.middle = v.M := by
  ext <;> simp [axes,middle,act,M,pole]

end Chambers.Flank.Well