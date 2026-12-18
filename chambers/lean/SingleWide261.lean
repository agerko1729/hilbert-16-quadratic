import BendScore261
import SingleDown261
open Set
noncomputable section
namespace Chambers.Flank.Well
open Chambers.Affine
variable (v : Well) {t : ℝ}
structure Wide : Prop where
  pos : 0<v.p
  unit : |v.g|=1
  right : 1<v.a
  left : 0<v.b
  lower : v.b<v.c

variable {v}
theorem Wide.base (h : v.Wide) (hp : 0<v.A) : v.Base := ⟨h.pos,h.unit,hp,h.right,h.left,h.lower⟩
theorem Wide.roots (h : v.Wide) : v.data.Roots :=
  ⟨zero_lt_one,h.left,zero_lt_one.trans h.right,h.left.trans h.lower,
   mul_pos_of_neg_of_neg (neg_neg_of_pos h.pos) (sub_neg.mpr h.right),
   mul_pos_of_neg_of_neg (neg_neg_of_pos h.pos) (sub_neg.mpr h.lower)⟩

theorem Wide.list (h : v.Wide) {z : Plane} (hz : vel (v.F t) z=0) :
    z=v.M ∨ z=v.pole v.a ∨ z=v.N ∨ z=v.pole (-v.c) := by
  have he := zero h.unit hz
  rw [raw,twice h.unit] at he
  have he := v.data.all h.roots he
  obtain ⟨a,b,x,y⟩ := v.cord
  rw [←redo h.unit z,←a,←b,←x,←y]
  rcases he with e|e|e|e <;> simp only [e,true_or,or_true]


theorem Wide.step (h : v.Wide) : 0<v.step :=
  div_pos (add_pos zero_lt_one h.left) (mul_pos (by norm_num) h.left)
theorem Wide.step_eq (h : v.Wide) : 2*v.b*v.step=1+v.b := by
  unfold Well.step;field_simp [h.left.ne']
theorem Wide.sideGap (h : v.Wide) : 0<v.sideGap :=
  sub_pos.mpr (h.lower.trans (lt_mul_of_one_lt_left (h.left.trans h.lower) h.right))
theorem Wide.gapTail (h : v.Wide) (he : t^2<v.width) : 0<v.tail t+v.b^2 := by
  have ha : 0<4*(1+v.p) := by linarith only [h.pos]
  have ht : 0<4*(1+v.p)*(v.tail t+v.b^2) := by
    have e : 4*(1+v.p)*(v.tail t+v.b^2)=(2*(1+v.p)*v.b+v.g*t)^2+(v.width-t^2) := by
      rcases (unit_iff _).mp h.unit with hg|hg <;> simp [tail,width,hg] <;> ring
    rw [e];exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sub_pos.mpr he)
  exact pos_of_mul_pos_right ht ha.le

theorem Wide.back (h : v.Wide) (he : t^2<v.width) : determinant (v.axes t)<0 := by
  have ht : determinant (v.axes t)= -(v.tail t+v.b^2)*v.step^2 := by
    rcases (unit_iff _).mp h.unit with hg|hg <;>simp [axes,determinant,wedge,hg] <;> ring
  rw [ht];exact mul_neg_of_neg_of_pos (neg_neg_of_pos (h.gapTail he)) (sq_pos_of_pos h.step)

theorem Wide.ear_eq (h : v.Wide) : v.ear t =
    ![0,0,v.step*v.p*v.b*v.sideGap-v.p*v.b*(v.a-1)*(1+v.c),0,
    -(v.step*v.p*v.b*v.sideGap), -v.g*v.step*v.p*v.b*(v.tail t+v.a*v.b*v.c),
    -v.step,0,v.shiftTime t-v.step*(v.A*v.b-t),v.step,v.step*(v.A*v.b-t),
    v.step*(v.p*v.a*v.b*v.c-(1-v.p)*v.tail t)] := by
  have ha := h.sideGap.ne'
  have hb := h.step.ne'
  funext i;fin_cases i <;>simp [ear,twin,Twin.Pair.form] <;> field_simp

theorem Wide.sec_pair (h : v.Wide) (he : t^2<v.width) :
    Pushes (v.axes t) v.middle (v.ear t) (-v.F t) := by
  refine ⟨(h.back he).ne,fun z => ?_⟩
  rw [h.ear_eq,F,v.terms h.unit]
  have hh := h.left.ne'
  rcases (unit_iff _).mp h.unit with hg|hg <;>
    ext <;> simp [pairH,hom,Offset.Raw.make,ext_apply,act,axes,middle,Well.sideGap,
      tail,shiftTime,Well.step,T,A,data,Binest.Data.E,Binest.Data.J,hg] <;> field_simp <;>ring

theorem Wide.ear_base (_h : v.Wide) : act (v.axes t) (1,0)+v.middle = v.M := by
  ext <;> simp [axes,middle,act,M,pole]


end Chambers.Flank.Well