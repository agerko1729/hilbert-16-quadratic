import CrowdBlocked261
import CrowdClear261

/-! Reflection and reversal variants of the localized comparison. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {f g : Coeff} {p : Plane} {K : Set Plane}

theorem empty_rev (hn : ¬occupied f p) : ¬occupied (-f) p := by
  have he : sizes (-f) p=sizes f p := sizes_orient (true,false) f p
  rwa [occupied_iff,he,←occupied_iff]
theorem Anchored.source_blocked (h : Anchored g p K) (hf : f ∈ U) (hn : ¬occupied f p)
    (he : zeros g = zeros f) (hp : vel g p = 0) (ha : Node.Focus (jac g p))
    (hb : 0 < tr g p) (hd : 0 < det f p) (ht : 0 < tr f p)
    (hw : ∀ q, 0 ≤ (jac g p).1.2*wedge (vel g q) (vel f q)) : False := by
  let M := standard g p
  let u := -act M p
  have h₀ : determinant M = (jac g p).1.2 := determinant_standard _ _
  have hM : determinant M ≠ 0 := h₀.trans_ne (left_ne_zero_of_mul ha.offdiag.ne)
  let F := change M u f
  let G := change M u g
  have hF : Pushes M u f F := change_spec _ _ _ hM
  have hG : Pushes M u g G := change_spec _ _ _ hM
  have ho : act M p+u = 0 := add_neg_cancel _
  have ho' : place M u p = 0 := ho
  have he' : zeros G = zeros F := by
    ext q
    obtain ⟨v,rfl⟩ := surj_frame hF q
    rw [frame_zeros hG,frame_zeros hF,he]
  have h₁ : 0 < determinant M*(jac g p).1.2 := by rw [←h₀]; exact mul_self_pos.mpr hM
  have hg := rotor_push hp ha hG ho h₁
  have hi : Inward F G := by
    intro q
    obtain ⟨v,rfl⟩ := surj_frame hF q
    rw [hG.forward,hF.forward,act_wedge,h₀]
    exact hw v
  obtain ⟨htf,hdf⟩ := hF.eigenvalues p
  obtain ⟨htg,hdg⟩ := hG.eigenvalues p
  rw [ho] at htf hdf htg hdg
  have hr := inward_rotor hg (htg.symm ▸ hb) (he'.subset hg.base)
    (hdf.symm ▸ hd) (htf.symm ▸ ht) (Eventually.of_forall hi)
  have hc := h.push hG
  rw [ho'] at hc
  have he : ¬occupied F 0 := by
    rw [occupied_iff,←ho,←hF.sizes_eq]
    exact mt occupied_iff.mpr hn
  exact (hc.guard hg (hdg.symm ▸ focus_index ha)).blocked hr (hF.regular.mpr hf)
    he (hdf.symm ▸ hd) (htf.symm ▸ ht) hi he' (fun q hq => hc.knots q hq.1)

theorem OrderedFocus.bare (h : OrderedFocus f g p) (hg : 0 < tr g p)
    (hK : Anchored g p K) (hf : f ∈ U) (hn : ¬occupied f p)
    (he : zeros g = zeros f) (hp : vel g p = 0) (ha : Node.Focus (jac g p)) : False :=
  hK.source_blocked hf hn he hp ha hg h.index (pos_of_mul_pos_left h.stability hg.le)
    (fun q => nonneg_of_mul_nonneg_right (by rw [←mul_assoc]; exact h.turn q) hg)

theorem OrderedFocus.blocked (h : OrderedFocus f g p) (hK : Anchored g p K)
    (hf : f ∈ U) (hn : ¬occupied f p) (he : zeros g = zeros f)
    (hp : vel g p = 0) (ha : Node.Focus (jac g p)) : False := by
  rcases lt_or_gt_of_ne (right_ne_zero_of_mul h.stability.ne') with ht|ht
  · exact h.neg.bare (by rw [Node.neg_tr]; exact neg_pos.mpr ht) hK.neg
      ((neg_U f).mpr hf) (empty_rev hn) (by rw [neg_knots,neg_knots,he])
      (by rw [Node.neg_vel,hp,neg_zero]) (neg_focus ha)
  exact h.bare ht hK hf hn he hp ha


theorem period_anchored (hp : (field g).PeriodicOrbit K) (hs : FourCycles.Surrounds K p) : Anchored g p K := by
  obtain ⟨z,T,hz,he⟩ := Lift.of_periodic hp
  obtain ⟨v,hv,ha⟩ := has_root g
  obtain ⟨q,hq,hh⟩ := Collar.meet hs hv
  exact ⟨lift_eq he ▸ closed_carrier hz,q,hq,line_ang hv ha hh⟩

theorem OrderedFocus.clear (h : OrderedFocus f g p) (hf : f∈U) (hn : ¬occupied f p)
    (he : zeros g=zeros f) (hz : vel g p=0) (ha : Node.Focus (jac g p)) :
    ¬Tests.At g p ∧ Safe g p := by
  refine ⟨?_,fun _ hk _=> h.blocked hk hf hn he hz ha⟩
  intro hu
  obtain ⟨G,hG,hs⟩ := hu.showUp.resolve_left (fun e=>right_ne_zero_of_mul h.stability.ne' ((field_trace _ _).symm.trans e))
  exact h.blocked (period_anchored hG hs) hf hn he hz ha
end Chambers.Wheel
