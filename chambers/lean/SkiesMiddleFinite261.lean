import SkiesMiddleStable261

/-! Return-map restrictions on the central finite-circuit side. -/
open Set Function
noncomputable section
namespace Chambers.Skies.Median
open Chambers.Affine Chart Wheel Trine
variable {w : Data} (h : w.Roots) {S : Set Plane}
include h
theorem usable (hd : (hi w).δ<0) : ∃p:Pole w,p.Usable := by
  obtain ⟨p,hp⟩ := choice h 1 (.inl rfl)
  exact ⟨p,h,hp,hd⟩
theorem trace_id : w.U₁ w.C=w.m+rise w*w.C*split w := by
  have he := split_id h
  unfold Data.U₁ Data.D Data.m Data.N rise at *
  linear_combination -w.C*he
theorem m_neg (ht : tr w.f w.q≤0) (hs : 0<split w) : w.m<0 := by
  have he := h.tq
  rw [trace_id h] at he
  linarith only [he,mul_pos (mul_pos (rise_pos h) h.hC) hs,mul_nonpos_of_nonneg_of_nonpos h.hC.le ht]
theorem center_level : 0<w.q.2 := by rw [w.zenith];exact one_div_pos.mpr h.hC

theorem expels (ht : tr w.f w.q<0) (hu : 0≤test w) : Sct.Expels (field w.f) w.q := by
  intro G hs P x hP
  have hc : Binest.Circle w.f w.q G := ⟨hP.1,hs,h.zn.2.1⟩
  rcases strong h ht hc with hh|hh
  · obtain ⟨p,hp⟩ := usable h hh.2.2.2
    exact hp.repels ht (m_neg h ht.le (h.hC.trans hh.2.1)) _ hs _ _ hP
  exact (hh.1.not_ge hu).elim
theorem strong_sink (ht : tr w.f w.q<0) (hu : 0≤test w) : Tests.Signed (field w.f) w.q (-1) := by
  have he := expels h ht hu
  have hi := (field_trace _ _).trans_lt ht
  rw [h.spec] at he hi ⊢
  refine ⟨he.subsingle (center_level h),fun G hG hs=>⟨by linarith only [hi],?_⟩⟩
  intro P x hP;linarith only [he G hs P x hP]
theorem ceiling (hu : 0≤test w) (ht : tr w.f w.q≠0) : Tests.Ceiling (field w.f) w.q := by
  by_cases hh : ((field w.f).nest w.q).Nonempty
  swap;exact (show Tests.Narrow _ _ from fun _ h _ _ => (hh ⟨_,h⟩).elim).ceiling
  obtain ⟨G,hG⟩ := hh
  obtain ⟨p,hp⟩ := usable h (upper_test h ⟨hG.1.1,hG.2.2,h.zn.2.1⟩ hu)
  exact hp.ceiling ht
theorem stable (hu : 0≤test w) (ht : 0<tr w.f w.q) : Sct.Stable (field w.f) w.q := by
  intro hr G hs P x hP
  obtain ⟨p,hp⟩ := usable h (upper_test h ⟨hP.1,hs,h.zn.2.1⟩ hu)
  exact hp.stable ht hr _ hs _ _ hP
theorem contracts_side (ht : 0≤tr w.f w.q) (hs : tr w.f w.s≤0 ∨ 0≤w.m)
    (hh : (hi w).δ<0) : Fence.Strict (field w.f) w.q := by
  obtain ⟨p,hp⟩ := usable h hh
  rcases lt_or_ge w.m 0 with hm|hm
  · intro G hG P x hP
    have hc : Binest.Circle w.f w.q G := ⟨hP.1,hG,h.zn.2.1⟩
    have hF := hc.focus
    rw [Node.Focus,trace_jac,determinant_jac] at hF
    exact hp.opposite ht hF hm (hs.resolve_right hm.not_ge) _ hG _ _ hP
  rcases ht.eq_or_lt with ht|ht
  · have hv := le_of_not_gt (fun hh=>hm.not_gt (m_neg h ht.ge hh))
    refine strict h (hi w) ht.ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hv.trans h.hC.le)) ?_)
    exact (mul_pos_of_neg_of_neg (show (-1:ℝ)<0 by norm_num) hh).le
  exact hp.contracts ht hm
theorem contracts (hu : 0≤test w) (ht : 0≤tr w.f w.q) (hs : tr w.f w.s≤0 ∨ 0≤w.m) :
    Fence.Strict (field w.f) w.q := by
  intro G hG P x hP
  exact contracts_side h ht hs (upper_test h ⟨hP.1,hG,h.zn.2.1⟩ hu) _ hG _ _ hP
end Chambers.Skies.Median