import CapFrame261

/-!
# Strict turns with a single angular direction

Compact and antipodal comparisons together exclude every
periodic orbit and every directed saddle circuit.
-/
open Set
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {f g : Coeff} {p a v : Plane}

def StrictAt (f g : Coeff) (p : Plane) :=
  ∀ q w, hom g q w ≠ 0 → 0 < handed g p*wedge (hom g q w) (hom f q w)

theorem StrictAt.neg (hs : StrictAt f g p) : StrictAt (-f) (-g) p := by
  have he (f : Coeff) (q : Plane) (w : ℝ) : hom (-f) q w = -hom f q w := by
    rw [←neg_one_smul ℝ f,smul_hom,neg_one_smul]
  intro q w hq
  rw [he,neg_ne_zero] at hq
  rw [he,he,neg_handed,show ∀ s t : Plane, wedge (-s) (-t) = wedge s t by intro s t; simp [wedge]]
  exact hs q w hq

theorem Bar.source_excluded (h : Bar g p a v) (hf : f ∈ U) (hn : NoOrbit f)
    (he : zeros g = zeros f) (hp : vel g p = 0) (ha : Node.Focus (jac g p))
    (hu : UniqueLine f) (hu' : UniqueLine g) (hg : LeadingRegular g)
    (hb : 0 < tr g p) (ho : OrderedFocus f g p) (hs : StrictAt f g p) : False := by
  let M := Bar.matrix g p a v
  let u := -act M p
  have hM := left_ne_zero_of_mul (h.direct ha).ne'
  let F := change M u f
  let G := change M u g
  have hF : Pushes M u f F := change_spec _ _ _ hM
  have hG : Pushes M u g G := change_spec _ _ _ hM
  have he' : zeros G = zeros F := by
    ext q
    obtain ⟨r,rfl⟩ := surj_frame hF q
    rw [frame_zeros hG,frame_zeros hF,he]
  have hw (q : Plane) (w : ℝ) (he : hom g q w ≠ 0) :
      0 < determinant M*wedge (hom g q w) (hom f q w) := by
    have hh := hs q w he
    rw [handed,mul_assoc] at hh
    rw [h.det_matrix,mul_assoc]
    exact mul_pos (sq_pos_of_ne_zero h.off) (pos_of_mul_pos_right hh hb.le)
  have hi : StrictOrder F G := by
    constructor
    · intro q hq
      obtain ⟨r,rfl⟩ := surj_frame hF q
      rw [hG.forward,hF.forward,act_wedge]
      exact hw _ 1 (mt (frame_zeros hG r).mpr hq)
    intro q hq
    let r := act (inv M) q
    have hr : act M r = q := act_inv _ _ hM
    rw [←hr,hG.boundary,hF.boundary,act_wedge]
    exact hw _ 0 (hg r (hF.inverse.act_ne hq))
  have h₀ : act M p+u = 0 := add_neg_cancel _
  obtain ⟨htf,hdf⟩ := hF.eigenvalues p
  have htg := (hG.eigenvalues p).1
  rw [h₀] at htf hdf htg
  exact (h.make ha hp hu' hG).excluded hi (hu.push hF) (hF.regular.mpr hf)
    (hn.push hF) he' (hdf.symm ▸ ho.index) (htf.symm ▸ pos_of_mul_pos_left ho.stability hb.le) (htg.symm ▸ hb)

theorem Compare.one_direction (h : Compare f g) (ht : angularTag f = 1) (ht' : angularTag g = 1)
    (hs : ∀ p, vel g p = 0 → Node.Focus (jac g p) → StrictAt f g p) : g ∈ U := by
  apply (regular_iff _).mpr
  rintro (he|he|⟨z,T,hz,_⟩|he)
  · exact h.affine he
  · exact h.infinity he
  · exact h.no_orbit _ _ hz
  obtain ⟨N⟩ := network_of_circuit he
  obtain ⟨p,q,a,v,hN⟩ := Network.antipodal h.infinity
    (fun p hp hd => h.affine ⟨p,hp,.inl hd⟩) ht' (h.no_network N)
  have hp : p ∈ zeros g := by rw [hN.pair]; simp
  have ha : Node.Focus (jac g p) := by rw [Node.Focus,trace_jac,determinant_jac]; exact hN.first
  have hu : UniqueLine f := fun _ _ => Equator.radial_unique (fun he => no_event h.regular (.inr (.inl he))) ht
  have hu' : UniqueLine g := fun _ _ => Equator.radial_unique h.infinity ht'
  have hg := ((infinity_regular_iff g).mp h.infinity).1
  have hb := bar_of_poles hN
  have ho := h.focus _ hp ha
  have hs' := hs _ hp ha
  rcases lt_or_gt_of_ne (right_ne_zero_of_mul ho.stability.ne') with hv|hv
  · have hg' := ((infinity_regular_iff (-g)).mp (Node.neg_infinity h.infinity)).1
    exact hb.neg.source_excluded ((neg_U _).mpr h.regular) h.vacant.neg
      (by rw [neg_knots,neg_knots,h.fixed]) (by rw [Node.neg_vel,show vel g p = 0 from hp,neg_zero])
      (neg_focus ha) hu.neg hu'.neg hg' (by rw [Node.neg_tr]; exact neg_pos.mpr hv) ho.neg hs'.neg
  exact hb.source_excluded h.regular h.vacant h.fixed hp ha hu hu' hg hv ho hs'

end Chambers.Wheel
