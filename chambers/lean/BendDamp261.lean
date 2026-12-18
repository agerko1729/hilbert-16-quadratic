import BendRadial261
open Set
noncomputable section
namespace Chambers.Flank.Well
open Chambers.Affine
variable (v : Well) (t z s : ℝ)
def line := (v.tuck t z s).level
def endA := v.a/v.high s
def testZ := z/v.low z s
variable {v t z s}
theorem Room.bend_q (h : v.Room z s) : (v.line t z s).q<0 :=
  div_neg_of_neg_of_pos (by change -v.p+v.g*s<0; linarith only [h.index]) h.gain
theorem Room.bend_a (h : v.Room z s) (k : v.Base) : 1<v.endA s := by
  apply (one_lt_div h.high).mpr
  have hu := mul_pos (sub_pos.mpr k.right) h.gain
  unfold Well.high Well.gain at *
  nlinarith only [hu]
theorem Room.twist (h : v.Room z s) : v.twist z s*v.gain s=s*v.a*z :=
  div_mul_cancel₀ _ h.gain.ne'
theorem Room.bend_B (h : v.Room z s) :
    (v.line t z s).B=(t+2*(1+v.p)*v.twist z s)/(v.gain s*v.speed z s) := by
  unfold line Tuck.level tuck
  dsimp only
  rw [←h.twist]
  unfold Well.gain
  ring
theorem Room.bend_C (h : v.Room z s) :
    (v.line t z s).C=(-v.p*v.a*v.b*v.c-t*v.twist z s-(1+v.p)*(v.twist z s)^2)/(v.gain s*(v.speed z s)^2) := by
  unfold line Tuck.level tuck
  dsimp only
  rw [←h.twist]
  unfold Well.gain
  ring
theorem Room.bend_angular (h : v.Room z s) (he : t^2<v.width) :
    (v.line t z s).B^2+4*(1-(v.line t z s).q)*(v.line t z s).C<0 := by
  have eq : (v.line t z s).B^2+4*(1-(v.line t z s).q)*(v.line t z s).C =
      (t^2-v.width)/(v.gain s*v.speed z s)^2 := by
    rw [h.bend_B,h.bend_C,show (v.line t z s).q=(-v.p+v.g*s)/v.gain s from rfl]
    field_simp [h.gain.ne',h.speed.ne']
    unfold Well.gain width;ring
  rw [eq]
  exact div_neg_of_neg_of_pos (sub_neg.mpr he) (sq_pos_of_pos (mul_pos h.gain h.speed))

theorem Room.bend_polar (h : v.Room z s) (k : v.Base) (hs : 0≤s) :
    0<(1+2*(v.line t z s).q)*(v.line t z s).g := by
  have eq : (1+2*(v.line t z s).q)*(v.line t z s).g=(v.A+3*s)/v.gain s := by
    change (1+2*((-v.p+v.g*s)/v.gain s))*v.g=_
    field_simp [h.gain.ne']
    rcases (unit_iff _).mp k.unit with he|he <;> simp [Well.gain,A,he] <;> ring
  rw [eq]
  exact div_pos (by linarith only [hs,k.polar]) h.gain

theorem Fork.damping (w : v.Fork t) (h : v.Base) (k : v.NearEdge t z) (hw : v.p*(w.l-1)<1)
    (hs : s∈Icc 0 (v.window t z)) : (v.line t z s).B<0 := by
  have hz := h.left.trans k.1
  have hr := k.room h hs
  have hg := hr.gain
  have he := h.weight hz
  have hl : (1+v.p)*(w.l-1)<w.l := by linarith only [hw]
  have hn : v.a*(w.n-1)<w.n*(v.a-1) := by linarith only [w.hi]
  have hz' : z<(1+z)*v.gain s := by
    have hu := hr.low
    unfold low gain at *
    nlinarith only [hu]
  have hv : 2*s*v.weight z≤v.A*(w.l-1)*(w.n-1) := by
    have hu := (le_div_iff₀ he).mp hs.2
    rw [goal,w.duration] at hu
    linarith only [hu]
  have hp := h.pos
  have ha := zero_lt_one.trans h.right
  have hm := sub_pos.mpr (w.lo.trans w.lt)
  have hf := h.polar
  have hb := w.left
  have hc := w.middle
  have hk := sub_pos.mpr h.right
  have hd : 2*(1+v.p)*s*v.a*z < v.A*w.l*w.n*v.gain s := by
    apply lt_of_mul_lt_mul_right _ he.le
    have h₁ := mul_le_mul_of_nonneg_right hv (show 0≤(1+v.p)*v.a*z by positivity)
    have h₂ := mul_lt_mul_of_pos_right hl (show 0<v.A*(w.n-1)*v.a*z by positivity)
    have h₃ := mul_lt_mul_of_pos_right hn (show 0<v.A*w.l*z by positivity)
    have h₄ := mul_lt_mul_of_pos_right hz' (show 0<v.A*w.l*w.n*(v.a-1) by positivity)
    unfold weight at *
    linarith only [h₁,h₂,h₃,h₄]
  rw [hr.bend_B]
  apply div_neg_of_neg_of_pos _ (mul_pos hg hr.speed)
  apply neg_of_mul_neg_left _ hg.le
  have hu : (t+2*(1+v.p)*v.twist z s)*v.gain s =
      -v.A*w.l*w.n*v.gain s+2*(1+v.p)*s*v.a*z := by
    linear_combination v.gain s*w.prod + 2*(1+v.p)*hr.twist
  rw [hu]
  linarith only [hd]

end Chambers.Flank.Well