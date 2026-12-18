import CrowdLine261
import EllipticForce261

/-! Inward rotation of the occupied source. The formulas for
the motion follow EllipticStrong261, allowing additional
positive equilibria. Their signs are treated separately. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine Wheel
open Node.Elliptic (F M reachTime detM_pos rate_sign D_pos detM)
open Node (Focus left_tag jac_left)
variable {f : Coeff} {a b t : ℝ} {s : Plane}

structure Venture (a b : ℝ) (f : Coeff) (s : Plane) : Prop extends TurnBase f a b where
  regular : f∈U
  full : Full f
  station : vel f s=0
  saddle : det f s<0
  unique : ∀z,vel f z=0 → det f z<0 → z=s
  source : 0<tr f 0
  det_pos : 0<det f 0
  rotor : Rotor f
  dark : Dark f 0
  one : (sizes f 0).2=1

namespace Venture
variable (h : Venture a b f s)
include h

theorem occupied : Affine.occupied f 0 := occupied_iff.mpr (h.one.trans_ne one_ne_zero)
theorem focus : Focus (jac f 0) := by
  rw [Focus,trace_jac,determinant_jac];exact (occupied_focus h.occupied).2

theorem forward : 0 < (jac f 0).1.2 := by
  simpa [initial,act,wedge] using h.rotor.rot (1,0) (by simp)

theorem falls : Node.Elliptic.rate a b (jac f 0)<0 :=
  neg_pos.mp (pos_of_mul_pos_right (rate_sign h.pos h.focus) h.forward.le)

theorem duration : 0 < reachTime a b f := div_pos h.source (neg_pos.mpr h.falls)

theorem infinity (t : ℝ) : ¬badInfinity (F a b f t) ∧ angularTag (F a b f t)=1 :=
  Node.Elliptic.roots h.factor h.pos (regular_of_mem h.regular) t

theorem lead (t : ℝ) : leadingTag (F a b f t)=leadingTag f := left_tag (detM_pos h.pos t) _

theorem value (t : ℝ) :
    tr (F a b f t) 0 = (t-reachTime a b f)*Node.Elliptic.rate a b (jac f 0) := by
  rw [←trace_jac,F,jac_left,Node.Elliptic.slope,trace_jac]
  have he : reachTime a b f * (-Node.Elliptic.rate a b (jac f 0)) = tr f 0 := div_mul_cancel₀ _ (neg_pos.mpr h.falls).ne'
  linarith only [he]

theorem at_end : tr (F a b f (reachTime a b f)) 0=0 := by rw [h.value,sub_self,zero_mul]

theorem determinant_pos (t : ℝ) : 0<det (F a b f t) 0 := by
  rw [F,SaddleForm.det_left];exact mul_pos (detM_pos h.pos t) h.det_pos

theorem rotates (ht : t ∈ Icc 0 (reachTime a b f)) : Rotor (F a b f t) := by
  let g := F a b f t
  have ht' : 0≤tr g 0 := by rw [h.value];exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ht.2) h.falls.le
  have hr : tr g 0 ≤ tr f 0 := by
    rw [←trace_jac g,show g=leftPair f (M a b t) from rfl,jac_left,Node.Elliptic.slope,trace_jac]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.1 h.falls.le)
  have hd : det f 0 ≤ det g 0 := by
    rw [show g=leftPair f (M a b t) from rfl,SaddleForm.det_left,detM]
    exact le_mul_of_one_le_left h.det_pos.le (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (D_pos h.pos).le))
  have hx : Focus (jac g 0) := by
    rw [Focus,trace_jac,determinant_jac]
    linarith only [pow_le_pow_left₀ ht' hr 2,(occupied_focus h.occupied).2,hd]
  have hv : Node.Elliptic.rate a b (jac g 0)<0 := by
    rw [show g=leftPair f (M a b t) from rfl,jac_left,Node.Elliptic.flow,trace_jac]
    exact (sub_le_self _ (mul_nonneg ht.1 (mul_pos (D_pos h.pos) h.source).le)).trans_lt h.falls
  have hf := pos_of_mul_pos_left (rate_sign h.pos hx) (neg_pos.mpr hv).le
  exact ⟨by rw [F,SaddleForm.vel_left,h.rotor.base,act_zero],fun _ hp => pos_of_mul_pos_right (hx.sign hp) hf.le⟩

theorem lower (ht : t < reachTime a b f) : 0<tr (F a b f t) 0 := by
  rw [h.value];exact mul_pos_of_neg_of_neg (sub_neg.mpr ht) h.falls

theorem fixed (t : ℝ) (z : Plane) : vel (F a b f t) z=0 ↔ vel f z=0 := by
  change z∈zeros (leftPair f (M a b t)) ↔ z∈zeros f
  rw [Node.left_zeros (detM_pos h.pos t).ne']

theorem simple (t : ℝ) : SimpleZeros (F a b f t) := by
  intro z hz;rw [F,SaddleForm.det_left]
  exact mul_ne_zero (detM_pos h.pos t).ne' (simple_of_mem h.regular z ((h.fixed t z).mp hz))
theorem filled (t : ℝ) : Full (F a b f t) :=
  fun z v he=>h.full z v fun x hx=>he _ ((h.fixed _ _).mpr hx)
theorem base (t : ℝ) : TurnBase (F a b f t) a b :=
  ⟨(h.infinity _).1,(h.lead _).trans h.degree,(h.infinity _).2,h.pos,Node.Elliptic.factor h.factor t⟩

theorem forced (ht : t∈Ioo 0 (reachTime a b f)) : Tests.Forced (F a b f t) 0 := by
  obtain ⟨K,hK,_,h₀⟩ := h.occupied
  exact (Node.Elliptic.turn h.pos ht.1).forced (periodic_guard h.rotor h.det_pos hK.1 h₀)
    (RegularRim.of_orbit hK.1) (h.rotates ⟨ht.1.le,ht.2.le⟩)
    (h.lower ht.2) (h.determinant_pos _) (h.simple _) (leading_of_good_infinity (h.base _).inf)
theorem active (ht : t∈Icc 0 (reachTime a b f)) : Tests.At (F a b f t) 0 := by
  refine ⟨(h.rotates ht).base,h.determinant_pos _,?_⟩
  rcases ht.2.eq_or_lt with rfl|hv
  · left;rw [field_trace,h.at_end]
  rcases ht.1.eq_or_lt with he|he
  · subst t;rw [Node.Elliptic.start];exact (Crowd.station h.occupied).showUp
  exact .inr ((h.forced ⟨he,hv⟩).self_of_nhds (h.rotates ht).base)
theorem safe (ht : t∈Ioc 0 (reachTime a b f)) : Wheel.Safe (F a b f t) 0 := by
  intro K hK hs
  exact (Node.Elliptic.turn h.pos ht.1).no_network h.rotor h.regular h.source h.one
    (hK.guard (h.rotates ⟨ht.1.le,ht.2⟩) (h.determinant_pos _)) hs
end Venture
end Chambers.Fence.Crowd
