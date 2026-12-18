import AscendDuetRaise261

/-! Both finite equilibria are simple along the shear.
    At the terminal point only the upper trace can vanish. -/
open Set
noncomputable section
namespace Chambers.Ascend.Duets
open FourCycles (Params)
open Bautin (model)
open Bautin.Sky (Pure Flight)
variable {p : Params} {m a : Plane} {t : ℝ} {b : FourCycles.Positive.Profile}

open Fence.Two in
theorem find_zero (h : LargerSide p) : ∃m, p.field.eval m=0 ∧ 0<m.2 := by
  have ha : 0<project p 0 := by
    have := h.left;have := h.pos;have : 0<p.t := by unfold Params.t;positivity
    simp [project];positivity
  have hC : p.C<0 := by
    have := h.left
    have := left_k h
    have ht := h.theta
    unfold Params.θ at ht
    exact (le_add_of_nonneg_right (by positivity)).trans_lt ht
  have hb : project p 1<0 := by simpa [project] using hC
  have hc : Continuous (project p) := by unfold project;fun_prop
  obtain ⟨v,hv,hh⟩ := intermediate_value_Ioo' (show (0:ℝ)≤1 by norm_num) hc.continuousOn ⟨hb,ha⟩
  have hn := sub_pos.mpr hv.2
  let r := v/(1-v)
  have hr := div_pos hv.1 hn
  have he : quartic p r*(1-v)^4=project p v := by
    unfold quartic project r
    field_simp
  rw [value hr.ne',hh] at he
  have hg := (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (pow_ne_zero _ hn.ne'))).resolve_left (pow_ne_zero _ hr.ne')
  exact ⟨(p.xNull r,r),by rw [p.field_nullcline hr.ne',hg];rfl,hr⟩


structure Banks (p : Params) (b : FourCycles.Positive.Profile) (m : Plane) : Prop extends Well p m where
  cold : Cold p b
  below : Fence.Two.Below p
  band : Band p
  trace : p.field.trace m≤0

theorem Banks.lower (h : Banks p b m) (he : p.field.eval a=0) (hy : a.2<0) :
    a.2< -1 ∧ 0<p.field.det a ∧ p.field.trace a<0 := by
  obtain ⟨_,_,hv,hd,ht⟩ := axis_zero h.region he
  have hr : a.2< -1 := lt_of_not_ge (fun ha => (h.below _ ⟨ha,hy⟩).ne' hv)
  refine ⟨hr,?_,?_⟩
  · rw [hd]
    exact mul_pos (neg_pos.mpr hy) (h.cold.negative hr hv)
  rw [ht,Params.h]
  exact div_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (sub_neg.mpr (hy.trans h.region.pos)) (by linarith)) hy

theorem Banks.pure (h : Banks p b m) : Pure (model p) := by
  intro x he
  rw [←evalu] at he
  rw [←determinant]
  rcases lt_or_gt_of_ne (axis_zero h.region he).1 with hx|hx
  · exact (h.lower he hx).2.1
  rw [h.unique x hx he];exact h.positive

theorem Banks.lower_well (h : Banks p b a) {m : Plane}
    (hm : p.flipped.field.eval m=0) (hy : 0<m.2) : Well p.flipped m := by
  have w := h.region
  have hw := w.mirror
  have hu := w.pure_back h.pure
  have hp : 0<p.flipped.field.det m := by
    rw [determinant]
    exact hu m ((evalu _ _).symm.trans hm)
  refine ⟨hw,hy,hm,hp,?_⟩
  intro a ha hz
  have he {s : Plane} (hs : 0<s.2) (he : p.flipped.field.eval s=0) :
      -p.A*s.2< -1 ∧ p.R (-p.A*s.2)=0 := by
    have hv := (axis_zero hw he).2.2.1
    rw [p.flipped_R w.pos.ne',div_eq_zero_iff] at hv
    have hR := hv.resolve_right (pow_ne_zero _ w.pos.ne')
    have hr : -p.A*s.2<0 := mul_neg_of_neg_of_pos (neg_neg_of_pos w.pos) hs
    exact ⟨lt_of_not_ge (fun e => (h.below _ ⟨e,hr⟩).ne' hR),hR⟩
  obtain ⟨h₁,h₂⟩ := he ha hz
  obtain ⟨h₃,h₄⟩ := he hy hm
  have hd := le_antisymm (le_of_not_gt (fun e => (h.cold.far h₁ h₂ e).ne h₄))
    (le_of_not_gt (fun e => (h.cold.far h₃ h₄ e).ne h₂))
  have hs := mul_left_cancel₀ (neg_ne_zero.mpr w.pos.ne') hd
  exact Prod.ext (by rw [(axis_zero hw hm).2.1,(axis_zero hw hz).2.1,hs]) hs


theorem Banks.still (h : Banks p b m) : Still p m :=
  ⟨h.toWell,h.pure,h.band.sink h.zero h.upper h.trace⟩

def Carry (p : Params) := ∃z∈p.flipped.field.marks,0<z.2

theorem Banks.safe (h : Banks p b m) (hv : Carry p) : ¬circuit (model p) := by
  obtain ⟨z,hz,hy⟩ := hv
  intro hc
  exact h.band.mirror.occupied hz hy ((h.region.circuit_emits h.pure hc).resolve_left h.still.safe)

theorem Reach.banks (h : Reach p b) (hd : b.d<0) (s : FourCycles.Saddle.Flights p) (ht : t∈Icc 0 1) :
    ∃u a,Banks (move p t) u a := by
  obtain ⟨u,hu⟩ := h.raise hd ht
  let w := h.pitch hd
  obtain ⟨m,he,hm⟩ := find_zero hu.toLargerSide
  have hh := w.mark_bounds h.repr s hd ht hm.le he
  have hw : Well (move p t) m := ⟨hu.toLargerSide,hm,he,hh.2.1,fun v hy hv =>
    w.marks_equal h.repr s hd ht hy.le hm.le hv he⟩
  exact ⟨u,m,hw,hu.toCold,hu.below,band hu.toLargerSide hu.repr hu.bound,hh.2.2⟩

theorem Banks.cool (h : Banks p b m) (ht : 0<p.α) : p.field.trace m<0 := by
  apply lt_of_le_of_ne h.trace
  intro e
  rw [Params.mark_trace h.region.hp h.upper h.zero,Params.h,div_eq_zero_iff] at e
  have hu : m.2=p.A := sub_eq_zero.mp ((mul_eq_zero.mp (e.resolve_right h.upper.ne')).resolve_right (by linarith [h.upper]))
  have hr := (axis_zero h.region h.zero).2.2.1
  rw [hu] at hr
  simp [Params.α,hr] at ht

end Chambers.Ascend.Duets
