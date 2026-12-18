import PivotTransport261

/-! Comparison at several affine foci. The hypothesis on each
surviving focus uses its own orientation and source-time convention.
No conditions are imposed at marks which have become nodes. -/
open Filter Set
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {f g : Coeff} {p : Plane} {K : Set Plane}

structure Pull (f g : Coeff) (p : Plane) : Prop where
  focus : tr f p^2 < 4*det f p
  aligned : 0 < Network.sense f p * Network.sense g p
  inward : ∀ q, 0 ≤ tr f p * (Network.sense f p * wedge (vel g q) (vel f q))

theorem Pull.neg (h : Pull f g p) : Pull (-f) (-g) p := by
  refine ⟨by simpa [Node.neg_tr,Node.neg_det] using h.focus,
    by simpa [sense_neg] using h.aligned,?_⟩
  intro q
  simpa [Node.neg_tr,sense_neg,Node.neg_vel,wedge] using h.inward q

theorem Round.source_excluded (h : Round g p K) (hf : f ∈ U) (ho : NoOrbit f)
    (he : zeros g = zeros f) (hr : Pull f g p) (hp : 0 < tr f p) : False := by
  let M := standard f p
  let u := -act M p
  let F := change M u f
  let G := change M u g
  have hm : determinant M = Network.sense f p := determinant_standard _ _
  have hn := left_ne_zero_of_mul hr.aligned.ne'
  have ht : Pushes M u f F := change_spec _ _ _ (hm.trans_ne hn)
  have hu : Pushes M u g G := change_spec _ _ _ (hm.trans_ne hn)
  have hb : act M p+u = 0 := add_neg_cancel _
  have hv : vel f p = 0 := he.subset h.zero
  have hfocus : Node.Focus (jac f p) := by simpa [Node.Focus,trace_jac,determinant_jac] using hr.focus
  have hrot : Rotor F := rotor_push hv hfocus ht hb (by rw [hm]; exact mul_self_pos.mpr hn)
  obtain ⟨hguard,hg⟩ := h.guard hu hb (by rw [hm]; exact hr.aligned)
  have hdet : 0 < det F 0 := by
    rw [←hb,(ht.eigenvalues _).2]
    linarith only [hr.focus,sq_nonneg (tr f p)]
  have htr : 0 < tr F 0 := by rw [←hb,(ht.eigenvalues _).1]; exact hp
  have hs : zeros G = zeros F := by
    ext q
    obtain ⟨r,rfl⟩ := surj_frame ht q
    rw [frame_zeros hu,frame_zeros ht,he]
  have hin : Inward F G := by
    intro q
    obtain ⟨r,rfl⟩ := surj_frame ht q
    rw [ht.forward,hu.forward,act_wedge,hm]
    exact nonneg_of_mul_nonneg_right (hr.inward r) hp
  exact hguard.excluded hrot (ht.regular.mpr hf) (ho.push ht) hdet htr hin hs hg

theorem Round.excluded (h : Round g p K) (hf : f ∈ U) (ho : NoOrbit f)
    (he : zeros g = zeros f) (hr : Pull f g p) : False := by
  have hd : 0 < det f p := by linarith only [hr.focus,sq_nonneg (tr f p)]
  rcases lt_or_gt_of_ne (trace_ne_zero hf _ (he.subset h.zero) hd) with ht|ht
  · have he' : zeros (-g) = zeros (-f) := by
      ext q
      change vel (-g) q = 0 ↔ vel (-f) q = 0
      rw [Node.neg_vel,Node.neg_vel,neg_eq_zero,neg_eq_zero]
      exact Set.ext_iff.mp he q
    exact h.neg.source_excluded ((neg_U f).2 hf) ho.neg he' hr.neg (by simpa [Node.neg_tr] using ht)
  exact h.source_excluded hf ho he hr ht

def Compatible (f g : Coeff) : Prop := zeros g = zeros f ∧
  ∀ p, vel g p = 0 → tr g p^2 < 4*det g p → Pull f g p

theorem Compatible.no_orbit (h : Compatible f g) (hf : f ∈ U) (ho : NoOrbit f) : NoOrbit g := by
  intro z T hh
  obtain ⟨p,hp⟩ := round_orbit hh
  exact hp.excluded hf ho h.1 (h.2 p hp.zero hp.focus)

theorem Compatible.not_interior (h : Compatible f g) (hf : f ∈ U) (ho : NoOrbit f)
    (hi : ¬badInfinity g) (ha : ¬badFinite g) (N : Network g) : ¬N.Interior := by
  intro H
  obtain ⟨p,hp⟩ := N.pivot_interior hi ha H
  obtain ⟨K,hK⟩ := round_network H hp
  exact hK.excluded hf ho h.1 (h.2 p hp.zero hp.focus)

theorem Compatible.turn_finite (h : Compatible f g) (hf : f ∈ U) (ho : NoOrbit f)
    (hi : ¬badInfinity g) (ha : ¬badFinite g) (hN : ∀ N : Network g, N.Interior) :
    g ∈ U ∧ NoOrbit g := by
  have hb := h.no_orbit hf ho
  refine ⟨(regular_iff _).mpr ?_,hb⟩
  rintro (he|he|⟨z,T,hz,_⟩|hc)
  · exact ha he
  · exact hi he
  · exact hb _ _ hz
  obtain ⟨N⟩ := network_of_circuit hc
  exact h.not_interior hf ho hi ha N (hN N)

theorem Compatible.turn_nonpositive (h : Compatible f g) (hf : f ∈ U) (ho : NoOrbit f)
    (hi : ¬badInfinity g) (ha : ¬badFinite g) (hl : leadingTag g ≠ 2) :
    g ∈ U ∧ NoOrbit g :=
  h.turn_finite hf ho hi ha (fun N => N.interior hi hl)

end Chambers.Wheel