import SkiesMiddleRate261
import SinkAbsent261

/-! The integrated test and the two alternatives for
a strong central sink supporting an orbit. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median
open Chambers.Affine Chart Wheel Trine
variable {w : Data} {G : Set Plane} (h : w.Roots)
include h
theorem strict (r : Mast w) (ht : tr w.f w.q≤0) (hd : (split w-w.C)*(r.σ*r.δ)≤0) :
    Fence.Strict (field w.f) w.q := by
  intro G hG P y hP
  obtain ⟨T,hT,z,hz,hper,hΓ,_,hm⟩ := hP.multiplier
  have ha : Binest.Circle w.f w.q G := ⟨hP.1,hG,h.zn.2.1⟩
  have hb (t : ℝ) : r.Domain (z t) := cone h r ha (hΓ ▸ mem_range_self t)
  let g := fun t=> r.impulse (z t)
  let l := fun t=> (field w.f).trace (z t)
  have he (t : ℝ) : Defect w (z t) (l t-g t) := by
    unfold l;rw [field_trace];exact r.effect h (hb t) ht hd
  have hj (t : ℝ) : HasDerivAt (r.path ∘ z) (g t) t := by
    have hv := hz t
    rw [field_eval] at hv
    exact r.progress h hv (hb t)
  have hg : Continuous g := continuous_iff_continuousAt.mpr (fun t=>(r.cimp h (hb t)).comp (hz t).continuousAt)
  have hl : Continuous l := by
    have hv : Continuous z := continuous_iff_continuousAt.mpr (fun t=>(hz t).continuousAt)
    unfold l;simp_rw [field_trace,h.trace];fun_prop
  obtain ⟨v,hv,hv'⟩ := one_off h ha
  obtain ⟨s,rfl⟩ := hΓ.symm.subset hv
  obtain ⟨u,hu,hu'⟩ := hper.exists_mem_Ioc hT s 0
  have hv'' : l u<g u := sub_neg.mp ((he u).2 (hu' ▸ hv'))
  have hh := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hT hl.continuousOn hg.continuousOn
    (fun t _=>sub_nonpos.mp (he t).1) ⟨u,⟨hu.1.le,by simpa using hu.2⟩,hv''⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>hj t) (hg.intervalIntegrable _ _)] at hh
  have hv : z T=z 0 := by simpa using hper 0
  simp only [comp_apply,hv,sub_self] at hh
  rw [hm,Real.exp_lt_one_iff];exact hh

theorem strict_both (ht : tr w.f w.q≤0) (h₁ : (lo w).δ≤0) (h₂ : (hi w).δ≤0) :
    Fence.Strict (field w.f) w.q := by
  rcases le_total w.C (split w) with he|he
  · apply strict h (lo w) ht
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr he) (mul_nonpos_of_nonneg_of_nonpos zero_le_one h₁)
  apply strict h (hi w) ht
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he)
    (mul_nonneg_of_nonpos_of_nonpos (show (-1:ℝ)≤0 by norm_num) h₂)

theorem strong (ht : tr w.f w.q<0) (hc : Binest.Circle w.f w.q G) :
    (0<test w ∧ w.C<split w ∧ 0<(lo w).δ ∧ (hi w).δ<0) ∨
    (test w<0 ∧ split w<w.C ∧ (lo w).δ<0 ∧ 0<(hi w).δ) := by
  have hi (r : Mast w) : 0<(split w-w.C)*(r.σ*r.δ) := by
    by_contra! hd
    have he := strict h r ht.le hd
    have hu : 0<w.q.2 := by rw [w.zenith];exact one_div_pos.mpr h.hC
    have hz := (field_eval _ _).trans hc.zero
    have hp := (field_trace _ _).trans_lt ht
    have hq := hc.orbit
    rw [h.spec] at he hz hp hq
    exact he.sink_absent hu hz hp ⟨_,hq,hc.around⟩
  have ha := hi (lo w)
  have hb := hi (Median.hi w)
  rw [show (lo w).σ=1 from rfl,one_mul] at ha
  rw [show (Median.hi w).σ= -1 from rfl,neg_one_mul] at hb
  have hd := Mast.delta_diff w
  rcases mul_pos_iff.mp ha with he|he
  · have hr := neg_pos.mp (pos_of_mul_pos_right hb he.1.le)
    exact .inl ⟨pos_of_mul_pos_right (hd ▸ sub_pos.mpr (hr.trans he.2)) (add_pos h.posA h.v).le,
      sub_pos.mp he.1,he.2,hr⟩
  have hr := neg_neg_iff_pos.mp (neg_of_mul_pos_right hb he.1.le)
  exact .inr ⟨neg_of_mul_neg_right (hd ▸ sub_neg.mpr (he.2.trans hr)) (add_pos h.posA h.v).le,
    sub_neg.mp he.1,he.2,hr⟩
end Chambers.Skies.Median