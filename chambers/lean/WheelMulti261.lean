import WheelPlace261
import WheelLinear261
import NodalRegular261

/-!
# Inward comparison at several sources and sinks

No rotation assumption on the initial field is necessary. Periodic
orbits and bounded circuits are excluded. For leading degree different
from two this covers all circuits.
-/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {f g : Coeff} {p : Plane} {K : Set Plane}

theorem focus_index (h : Node.Focus (jac g p)) : 0 < det g p := by
  rw [Node.Focus,trace_jac,determinant_jac] at h
  nlinarith only [h,sq_nonneg (tr g p)]

theorem Anchored.source_excluded (h : Anchored g p K) (hf : f ∈ U) (hn : NoOrbit f)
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
  exact (hc.guard hg (hdg.symm ▸ focus_index ha)).excluded hr (hF.regular.mpr hf)
    (hn.push hF) (hdf.symm ▸ hd) (htf.symm ▸ ht) hi he' (fun q hq => hc.knots q hq.1)

/-- Orientation of a focus in the time direction in which it repels. -/
def handed (g : Coeff) (p : Plane) := tr g p * (jac g p).1.2

structure OrderedFocus (f g : Coeff) (p : Plane) : Prop where
  index : 0 < det f p
  stability : 0 < tr f p*tr g p
  turn : ∀ q, 0 ≤ handed g p * wedge (vel g q) (vel f q)

theorem neg_knots (f : Coeff) : zeros (-f) = zeros f := by
  ext q
  change vel (-f) q = 0 ↔ vel f q = 0
  rw [Node.neg_vel,neg_eq_zero]

theorem neg_focus (ha : Node.Focus (jac f p)) : Node.Focus (jac (-f) p) := by
  rw [Node.Focus,trace_jac,determinant_jac,Node.neg_tr,neg_sq,Node.neg_det]
  rwa [Node.Focus,trace_jac,determinant_jac] at ha

theorem neg_handed (f : Coeff) (p : Plane) : handed (-f) p = handed f p := by
  unfold handed
  rw [Node.neg_tr]
  simp only [jac,Pi.neg_apply]
  ring

theorem OrderedFocus.neg (h : OrderedFocus f g p) : OrderedFocus (-f) (-g) p := by
  refine ⟨by rw [Node.neg_det]; exact h.index,?_,?_⟩
  · rw [Node.neg_tr,Node.neg_tr,neg_mul_neg]; exact h.stability
  intro q
  rw [neg_handed,Node.neg_vel,Node.neg_vel,show wedge (-vel g q) (-vel f q) =
    wedge (vel g q) (vel f q) by simp [wedge]]
  exact h.turn q

theorem OrderedFocus.source (h : OrderedFocus f g p) (hg : 0 < tr g p)
    (hK : Anchored g p K) (hf : f ∈ U) (hn : NoOrbit f)
    (he : zeros g = zeros f) (hp : vel g p = 0) (ha : Node.Focus (jac g p)) : False :=
  hK.source_excluded hf hn he hp ha hg h.index (pos_of_mul_pos_left h.stability hg.le)
    (fun q => nonneg_of_mul_nonneg_right (by rw [←mul_assoc]; exact h.turn q) hg)

theorem OrderedFocus.excluded (h : OrderedFocus f g p) (hK : Anchored g p K)
    (hf : f ∈ U) (hn : NoOrbit f) (he : zeros g = zeros f)
    (hp : vel g p = 0) (ha : Node.Focus (jac g p)) : False := by
  rcases lt_or_gt_of_ne (right_ne_zero_of_mul h.stability.ne') with ht|ht
  · exact h.neg.source (by rw [Node.neg_tr]; exact neg_pos.mpr ht) hK.neg
      ((neg_U f).mpr hf) hn.neg (by rw [neg_knots,neg_knots,he])
      (by rw [Node.neg_vel,hp,neg_zero]) (neg_focus ha)
  exact h.source ht hK hf hn he hp ha

structure Compare (f g : Coeff) : Prop where
  regular : f ∈ U
  vacant : NoOrbit f
  fixed : zeros g = zeros f
  affine : ¬ badFinite g
  infinity : ¬ badInfinity g
  focus : ∀ p, vel g p = 0 → Node.Focus (jac g p) → OrderedFocus f g p

theorem Compare.no_orbit (h : Compare f g) : NoOrbit g := by
  intro z T he
  obtain ⟨p,K,hp,ha,hK⟩ := carrier_of_closed he
  exact (h.focus _ hp ha).excluded hK h.regular h.vacant h.fixed hp ha

theorem Compare.no_network (h : Compare f g) (N : Network g) : ¬ N.Interior := by
  intro hi
  by_cases hp : ∃ p, vel g p = 0 ∧ 0 < det g p
  · obtain ⟨p,hp,hp'⟩ := hp
    obtain ⟨q,K,hq,ha,hK⟩ := carrier_of_network hi h.affine h.infinity hp hp'
    exact (h.focus _ hq ha).excluded hK h.regular h.vacant h.fixed hq ha
  have hc : Collar.Clear g := by
    intro p he
    left
    exact lt_of_le_of_ne (le_of_not_gt fun hd => hp ⟨p,he,hd⟩)
      (fun hz => h.affine ⟨p,he,.inl hz⟩)
  obtain ⟨p,hp⟩ := N.inhabit
  exact hc.acyclic h.infinity
    ⟨p,Relation.TransGen.lift id (fun _ _ h' => h'.2.2) _ _ (N.go _ hp _ hp)⟩

theorem Compare.mem (h : Compare f g) (hl : leadingTag g ≠ 2) : g ∈ U := by
  apply (regular_iff _).mpr
  rintro (he|he|⟨z,T,hz,_⟩|he)
  · exact h.affine he
  · exact h.infinity he
  · exact h.no_orbit _ _ hz
  obtain ⟨N⟩ := network_of_circuit he
  exact h.no_network N (N.interior h.infinity hl)

end Chambers.Wheel
