import CrowdCold261

/-! The lower side is free whenever its trace is positive
and the upper side has a candidate. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
open Offset (Raw)
variable {p : Raw} {m : Plane} {w : Binest.Data} {t : ℝ}

theorem Cold.safe (h : Cold p m) (hs : SimpleZeros p.make) (hz : vel p.make m=0)
    (hy : 0<m.2) (hf : (tr p.make m)^2<4*det p.make m) (ht : tr p.make m<0) : Wheel.Safe p.make m := by
  have a := Tests.back hz hy
  have he : Tests.shift (Tests.recenter p m)=m := by simp [Tests.shift,Tests.recenter]
  have hh : Cold (Tests.unpack (Tests.recenter p m)) (Tests.shift (Tests.recenter p m)) := by
    rwa [Tests.pack hz,he]
  obtain ⟨ha,hb⟩ := a.eigenvalues m
  simp only [act_id,add_neg_cancel] at ha hb
  apply Wheel.Safe.pull a
  rw [act_id,add_neg_cancel]
  apply hh.barrier (Tests.normal hy) (Wheel.simple_push a hs) (mt a.inverse.infinity h.1.infinity) (ha.trans_lt ht)
  rwa [Node.Focus,trace_jac,determinant_jac,ha,hb]

theorem Roots.opp_cold (h : Roots w) (ho : Oval (w.chart t)) (ht : t≤0)
    (hd : t≠0 ∨ 0<w.D) : Cold (opp (w.chart t)) (-w.b) := by
  refine ⟨ho.opp,ht,?_⟩
  rcases hd with hd|hd
  · refine .inr ⟨ht.lt_of_ne hd,?_⟩
    have hk := pos_of_mul_pos_right (right_form w ▸ h.right) h.B.le
    change -w.D * -(-1/w.B)<w.P*1
    rw [neg_div,neg_neg,mul_one,one_div,←div_eq_mul_inv]
    exact (div_lt_iff₀ h.B).mpr (by linarith only [hk])
  exact .inl (neg_neg_of_pos hd)

theorem Roots.unfed (h : Roots w) (ho : Oval (w.chart t)) (ht : 0<tr (w.F t) w.b)
    (hd : t≠0 ∨ 0<w.D) : ¬Carries (w.chart t) w.b := by
  rcases lt_or_ge 0 t with hu|hu
  · exact h.unmarked ho hu.ne' ht
  intro hc
  apply (h.opp_cold ho hu hd).forbid _ (neg_pos.mpr h.sides.2.1) _ hc.opp
  · rw [opp_vel];exact (h.poles t).2.1
  rw [opp_tr];exact neg_neg_of_pos ht

theorem Roots.low_bar (h : Roots w) (ho : Oval (w.chart t)) (ht : 0<tr (w.F t) w.b)
    (hd : t≠0 ∨ 0<w.D) (hf : (tr (w.F t) w.b)^2<4*det (w.F t) w.b) : Wheel.Safe (w.F t) w.b := by
  let p := w.chart t
  have h₁ : vel (opp p).make (-w.b)=0 := by rw [opp_vel];exact (h.poles t).2.1
  have h₂ : tr (opp p).make (-w.b)<0 := by rw [opp_tr];exact neg_neg_of_pos ht
  have h₃ : (tr (opp p).make (-w.b))^2<4*det (opp p).make (-w.b) := by rwa [opp_det,opp_tr,neg_sq]
  have h₄ : SimpleZeros (opp p).make := simple_opp (h.simple t)
  have h₅ : 0<(-w.b).2 := neg_pos.mpr h.sides.2.1
  have h₆ : Wheel.Safe (opp p).make (-w.b) := by
    rcases lt_or_ge 0 t with hu|hu
    · exact sink_safe ⟨ho.opp,hu,(h.full _).opp⟩ h₄ h₁ h₅ h₃ h₂
    exact (h.opp_cold ho hu hd).safe h₄ h₁ h₅ h₃ h₂
  have a := opp_frame p
  rw [neg_one_smul] at a
  apply Wheel.Safe.rev
  apply Wheel.Safe.pull a
  rw [show act (-Id2) w.b+0= -w.b by ext <;> simp [act,Id2]]
  exact h₆

theorem Roots.before (h : Roots w) (ho : Oval (w.chart t)) (hc : Tests.At (w.F t) w.a) :
    t≠0 ∨ 0<w.D := by
  by_cases ht : t=0
  · subst t
    right
    rcases hc.showUp with ht|ht
    · rw [field_trace,w.rateL h.A.ne',div_eq_zero_iff] at ht
      have hu := ht.resolve_right h.A.ne'
      rw [left_form] at hu
      have he : w.P*w.A-w.D=0 := (mul_eq_zero.mp (by linarith only [hu])).resolve_left h.A.ne'
      have hp : 0<w.P := by unfold Binest.Data.P;linarith only [h.lo]
      linarith only [he,mul_pos hp h.A]
    exact ho.damping le_rfl h.sides.1 (carries_iff.mpr ht)
  exact .inl ht
end Chambers.Fence.Crowd
