import CrowdTie261

/-! Reciprocal coordinates on the four-station chart,
with three stations above the horizontal axis. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd
open Chart (pt)
variable {w : Binest.Data} {t : ℝ} {m : Plane}

structure Roots (w : Binest.Data) : Prop where
  lo : 0<w.q
  hi : w.q<1
  A : 0<w.A
  B : 0<w.B
  ax : w.A<w.X
  xy : w.X< -w.Y

theorem poles (w : Binest.Data) (ha : w.A≠0) (hb : w.B≠0) (hx : w.X≠0) (hy : w.Y≠0) (t : ℝ) :
    vel (w.F t) w.a=0 ∧ vel (w.F t) w.b=0 ∧ vel (w.F t) w.x=0 ∧ vel (w.F t) w.y=0 := by
  have hr := w.rectangular t
  exact ⟨(hr.root (neg_ne_zero.mpr ha)).mpr (by simp [Binest.Data.poly]),
    (hr.root hb).mpr (by simp [Binest.Data.poly]),(hr.root (neg_ne_zero.mpr hx)).mpr (by simp [Binest.Data.poly]),
    (hr.root hy).mpr (by simp [Binest.Data.poly])⟩

theorem left_form (w : Binest.Data) : w.left=w.A*(w.P*w.A-w.D) := by
  unfold Binest.Data.left Binest.Data.rise Binest.Data.fall Binest.Data.D Binest.Data.half Binest.Data.P;ring
theorem right_form (w : Binest.Data) : w.right=w.B*(w.P*w.B+w.D) := by
  unfold Binest.Data.right Binest.Data.rise Binest.Data.fall Binest.Data.D Binest.Data.half Binest.Data.P;ring
theorem diff (w : Binest.Data) : w.left-w.right=
    (w.A+w.B)*((1+w.q)*(w.A-w.B)-w.q*(w.X-w.Y)) := by
  rw [left_form,right_form];unfold Binest.Data.P Binest.Data.D;ring

namespace Roots
variable (h : Roots w)
include h
theorem X : 0<w.X := h.A.trans h.ax
theorem Y : w.Y<0 := neg_pos.mp (h.X.trans h.xy)
theorem right : 0<w.right := by
  rw [right_form]
  exact mul_pos h.B (by unfold Binest.Data.P Binest.Data.D;linarith only [h.B,mul_pos h.lo (show 0<w.A+w.X+w.B-w.Y by linarith only [h.A,h.X,h.B,h.Y])])
theorem poles (t : ℝ) :
    vel (w.F t) w.a=0 ∧ vel (w.F t) w.b=0 ∧ vel (w.F t) w.x=0 ∧ vel (w.F t) w.y=0 :=
  Crowd.poles _ h.A.ne' h.B.ne' h.X.ne' h.Y.ne t
theorem signs (t : ℝ) :
    0<det (w.F t) w.a ∧ 0<det (w.F t) w.b ∧ det (w.F t) w.x<0 ∧ 0<det (w.F t) w.y := by
  rw [w.detL h.A.ne',w.detR h.B.ne',w.detX h.X.ne',w.detY h.Y.ne,neg_lt_zero,neg_pos]
  have hq := mul_neg_of_pos_of_neg h.lo (sub_neg.mpr h.ax)
  have hqa := mul_pos h.lo (sub_pos.mpr (h.Y.trans h.B))
  refine ⟨div_pos (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hq (add_pos h.A h.B)) (by linarith only [h.ax,h.xy])) h.A,
    div_pos (mul_pos (mul_pos hqa (add_pos h.B h.A)) (add_pos h.B h.X)) h.B,
    div_pos (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hq (add_pos h.X h.B)) (by linarith only [h.xy])) h.X,
    div_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hqa (by linarith only [h.ax,h.xy])) (by linarith only [h.xy])) h.Y⟩
theorem all (hm : vel (w.F t) m=0) : m=w.a ∨ m=w.x ∨ m=w.b ∨ m=w.y :=
  (w.rectangular t).four (w.parameter t) one_ne_zero h.lo.ne' (fun u => by rw [Binest.Data.poly];ring) hm
theorem simple (t : ℝ) : SimpleZeros (w.F t) := by
  intro m hm
  obtain ⟨a,b,x,y⟩ := h.signs t
  rcases h.all hm with rfl|rfl|rfl|rfl
  · exact a.ne'
  · exact x.ne
  · exact b.ne'
  exact y.ne'
theorem full (t : ℝ) : Full (w.F t) := by
  obtain ⟨ha,hb,hx,_⟩ := h.poles t
  refine full_of_three ha hb hx ?_ ?_ ?_
  all_goals intro he;have he' := congrArg Prod.fst he
  all_goals simp only [Binest.Data.a,Binest.Data.b,Binest.Data.x,pt] at he'
  all_goals linarith only [he',h.A,h.B,h.ax]
theorem sides : 0<w.a.2 ∧ w.b.2<0 ∧ 0<w.x.2 ∧ 0<w.y.2 :=
  ⟨div_pos_of_neg_of_neg (by norm_num) (neg_neg_of_pos h.A),
    div_neg_of_neg_of_pos (by norm_num) h.B,
    div_pos_of_neg_of_neg (by norm_num) (neg_neg_of_pos h.X),div_pos_of_neg_of_neg (by norm_num) h.Y⟩
theorem lower (hz : vel (w.F t) m=0) (hy : m.2≤0) : m=w.b := by
  rcases h.all hz with rfl|rfl|rfl|rfl
  · exact (h.sides.1.not_ge hy).elim
  · exact (h.sides.2.2.1.not_ge hy).elim
  · rfl
  exact (h.sides.2.2.2.not_ge hy).elim

theorem other (hg : Oval (w.chart t)) (ht : w.right≤t) : Tests.At (w.F t) w.b := by
  have hd := (h.signs t).2.1
  have hz := (h.poles t).2.1
  refine ⟨hz,hd,?_⟩
  rcases ht.eq_or_lt with he|he
  · left;rw [field_trace,w.rateR h.B.ne',he,sub_self,zero_div]
  have ht' : tr (w.F t) w.b<0 := by rw [w.rateR h.B.ne'];exact div_neg_of_neg_of_pos (sub_neg.mpr he) h.B
  have hs : 0<tr (opp (w.chart t)).make (-w.b) := by rw [opp_tr];exact neg_pos.mpr ht'
  have hl : Lone (opp (w.chart t)) (-w.b) := by
    refine ⟨hg.opp,neg_pos.mpr h.sides.2.1,by rwa [opp_vel],by rwa [opp_det],hs.le,?_⟩
    intro z hy he
    have hn : vel (w.F t) (-z)=0 := by rw [Binest.Data.F,←opp_vel,neg_neg];exact he
    exact neg_eq_iff_eq_neg.mp (h.lower hn (neg_nonpos.mpr hy))
  have hf := Zeros.finite (leading_of_good_infinity hg.opp.infinity) (simple_opp (h.simple t))
  right;exact carries_iff.mp (carries_opp.mp (carries_iff.mpr (hl.loop hs hf)))

theorem both (hg : Oval (w.chart t)) (ht : w.right≤t) (ha : Tests.Present (field (w.F t)) w.a) :
    Both (w.chart t) w.a w.b :=
  ⟨hg,h.full _,h.simple _,⟨(h.poles _).1,(h.signs _).1,ha⟩,h.other hg ht,h.sides.1,h.sides.2.1⟩
theorem first (hg : Oval (w.chart w.left)) (ht : w.right≤w.left) : Both (w.chart w.left) w.a w.b :=
  h.both hg ht (.inl (by rw [field_trace,w.rateL h.A.ne',sub_self,zero_div]))
end Roots
end Chambers.Fence.Crowd
