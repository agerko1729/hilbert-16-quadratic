import CrowdUnfed261
import CrowdCode261

/-! Four-equilibrium fields in which the three nonsaddles have
negative trace, in the time convention of the crowded side. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
variable {w : Binest.Data} {t : ℝ} {z : Plane}

theorem Roots.focus_eq (h : Roots w) (hg : Oval (w.chart t)) (hz : vel (w.F t) z=0)
    (hf : (tr (w.F t) z)^2<4*det (w.F t) z) : z=w.a ∨ z=w.b := by
  rcases h.all hz with rfl|rfl|rfl|rfl
  · left;rfl
  · linarith only [hf,(h.signs t).2.2.1,sq_nonneg (tr (w.F t) w.x)]
  · right;rfl
  exact ((h.node hg).2.not_ge hf.le).elim

structure Sinks (w : Binest.Data) (t : ℝ) : Prop extends Roots w where
  oval : Oval (w.chart t)
  beginR : w.right<t
  endL : t<w.left

namespace Sinks
variable (h : Sinks w t)
include h
theorem mark : Tests.At (w.F t) w.b := h.toRoots.other h.oval h.beginR.le
theorem top : tr (w.F t) w.a<0 := by rw [w.rateL h.A.ne'];exact div_neg_of_neg_of_pos (sub_neg.mpr h.endL) h.A
theorem low : tr (w.F t) w.b<0 := by rw [w.rateR h.B.ne'];exact div_neg_of_neg_of_pos (sub_neg.mpr h.beginR) h.B
theorem good : condition (w.chart t) := ⟨h.oval,h.toRoots.right.trans h.beginR,h.toRoots.full t⟩
theorem free : ¬circuit (w.F t) := by
  intro hc
  obtain ⟨N⟩ := network_of_circuit hc
  have hs := h.toRoots.simple t
  obtain ⟨u,K,hu,hf,hk,hj⟩ := Wheel.anchored_network (interior h.oval hs h.good.2.2 N) hs h.oval.infinity h.mark.zero h.mark.det
  rw [Node.Focus,trace_jac,determinant_jac] at hf
  rcases h.toRoots.focus_eq h.oval hu hf with rfl|rfl
  · exact sink_safe h.good hs hu h.toRoots.sides.1 hf h.top K hk hj
  exact low_safe h.good hs h.mark h.toRoots.sides.2.1 K hk hj

theorem only {G : Set Plane} (hG : (field (w.F t)).PeriodicOrbit G) : FourCycles.Surrounds G w.b := by
  obtain ⟨q,⟨hz,hd⟩,hh,_⟩ := FourCycles.periodic_orbit_mark hG
  rw [field_trace,field_det] at hd
  rcases h.toRoots.focus_eq h.oval ((field_eval _ _).symm.trans hz) hd with rfl|rfl
  · exact (absent h.oval h.good.2.1 h.good.2.2 (h.toRoots.poles t).1 h.toRoots.sides.1 h.top
      (carries_iff.mpr ⟨G,hG,hh⟩)).elim
  exact hh
theorem regular : w.F t∈U := by
  apply (regular_iff _).mpr
  rintro (⟨z,hz,hn|⟨hd,he⟩⟩|hn|hn|hn)
  · exact h.toRoots.simple t z hz hn
  · rcases h.toRoots.focus_eq h.oval hz (by rw [he];linarith only [hd]) with rfl|rfl
    · exact h.top.ne he
    exact h.low.ne he
  · exact h.oval.infinity hn
  · refine Capture.nonneutral_of_hyperbolic ?_ hn
    intro G hG
    have hs := signed_low h.good h.mark.zero h.toRoots.sides.2.1 h.low.ne
    exact (hs.member ((field_eval _ _).trans h.mark.zero) hG (h.only hG)).2
  exact h.free hn
end Sinks
end Chambers.Fence.Crowd
