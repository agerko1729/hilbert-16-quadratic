import SingleBoat261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Flank.Arch
open Well
variable {g j x a t : ℝ} {v : Well}
def scale (j a t : ℝ) := (j-1)*(a+1)+(j-2)*t
def make (g j x a t : ℝ) : Well := ⟨1/j,a,x*scale j a t,(1-x)*scale j a t,g⟩
def sign (j x a t : ℝ) := 1+1/j+1/(a-1)-1/(a+t-1)-1/(1+x*scale j a t)-1/(1+(1-x)*scale j a t)
structure Floor (g j x : ℝ) : Prop where
  unit : |g|=1
  pos : 1<j
  polar : 0<(j-2)*g
  l : 0<x
  r : x<1/2
def mass (j x : ℝ) := 4*(1+j)*x*(1-x)
structure Lift (g j x a t : ℝ) : Prop extends Floor g j x where
  high : 1<a
  height : 0<scale j a t
  gap : (j-2)^2*(a+t)^2 < mass j x*a*(scale j a t)^2
  merit : 0<sign j x a t

theorem Floor.other (h : Floor g j x) : x<1-x := by linarith only [h.r]
theorem Floor.weight (h : Floor g j x) : 0<mass j x :=
  mul_pos (mul_pos (mul_pos (by norm_num) (add_pos zero_lt_one (zero_lt_one.trans h.pos))) h.l) (h.l.trans h.other)

theorem Floor.amp (h : Floor g j x) : 0<(make g j x a t).A := by
  have hp := zero_lt_one.trans h.pos
  have he : (make g j x a t).A=(j-2)*g/j := by unfold A make;dsimp;field_simp
  rw [he];exact div_pos h.polar hp

theorem Floor.scalar (h : Floor g j x) : (make g j x a t).seed=-(make g j x a t).A*(a+t) := by
  have hj := (zero_lt_one.trans h.pos).ne'
  unfold seed T A make scale;dsimp;field_simp;ring

theorem Floor.angle (h : Floor g j x) :
    (make g j x a t).seed^2 < (make g j x a t).width ↔
    (j-2)^2*(a+t)^2 < mass j x*a*(scale j a t)^2 := by
  have hh := (zero_lt_one.trans h.pos).ne'
  have he : (make g j x a t).width-(make g j x a t).seed^2=
      (mass j x*a*(scale j a t)^2-(j-2)^2*(a+t)^2)/j^2 := by
    rw [h.scalar]
    unfold width A make mass
    rcases (unit_iff _).mp h.unit with hg|hg <;> dsimp <;>rw [hg] <;>field_simp <;>ring
  rw [←sub_pos,he,div_pos_iff_of_pos_right (sq_pos_of_ne_zero hh),sub_pos]

theorem Floor.factor (h : Floor g j x) (ht : 1<a+t) :
    (make g j x a t).score=(make g j x a t).A*(a+t-1)*sign j x a t := by
  have hs := h.scalar (a:=a) (t:=t)
  unfold seed at hs
  have he : (make g j x a t).T-2*(make g j x a t).A=(make g j x a t).A*(a+t-1) := by linarith only [hs]
  rw [score,he]
  have hm : sign j x a t = (make g j x a t).testScore - 1/(a+t-1) := by unfold sign testScore make;dsimp;ring
  rw [hm];field_simp [(sub_pos.mpr ht).ne']

theorem Lift.stream (h : Lift g j x a t) (ht : 0<t) : (make g j x a t).Stream := by
  have hi := h.toFloor
  have hs : 1<a+t := h.high.trans (lt_add_of_pos_right a ht)
  have hp := hi.amp (a:=a) (t:=t)
  have hb : 0<(make g j x a t).b := mul_pos h.l h.height
  have hc : (make g j x a t).b<(make g j x a t).c := mul_lt_mul_of_pos_right hi.other h.height
  have hw : (make g j x a t).Wide := ⟨one_div_pos.mpr (zero_lt_one.trans h.pos),h.unit,h.high,hb,hc⟩
  have hn : (make g j x a t).seed<0 := by
    rw [hi.scalar];exact mul_neg_of_neg_of_pos (neg_neg_of_pos hp) (zero_lt_one.trans hs)
  have hm : 0<(make g j x a t).score := by rw [hi.factor hs];exact mul_pos (mul_pos hp (sub_pos.mpr hs)) h.merit
  have hv : (make g j x a t).Inlet := ⟨hw,hi.angle.mpr h.gap,sub_pos.mpr (hn.trans (mul_pos hp hb)),hm⟩
  apply hv.fails _ (.inl (hn.trans (mul_pos hp (hb.trans hc))))
  rw [hi.scalar,neg_mul,neg_neg]
  exact mul_lt_mul_of_pos_left (lt_add_of_pos_right a ht) hp
end Chambers.Flank.Arch