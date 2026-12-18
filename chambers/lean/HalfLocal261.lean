import HalfAxis261

/-! Transfer of the radial comparison while retaining the
horizontal line as a separating axis at infinity. -/
open Set Filter Function
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {f g F G : Coeff} {p u : Plane} {M : Matrix2} {K : Set Plane}

theorem AxisWeb.frame_spec (h : AxisWeb g p K) (hF : Pushes M u f F) (hG : Pushes M u g G)
    (ho : act M p+u = 0) (hd : determinant M = (jac g p).1.2)
    (ht : 0 < tr g p) (hsep : Separated f) (hfar : StrictFar f g p) :
    let S := place M u '' K
    ∃ Y, Spiral G S ∧ Horizon F G S Y := by
  let S := place M u '' K
  let Y := fun v => (act (inv M) v).2
  have he (q : Plane) : place M u q = act M (q-p) := by
    rw [act_sub,place,show u = -act M p by exact eq_neg_of_add_eq_zero_right ho]
    rfl
  have hh (v : Plane) (hv : v ≠ 0) : reaches S v ∨ Y v ≠ 0 ∧ 0 ≤ ang G v := by
    let w := act (inv M) v
    have hw : act M w = v := act_inv _ _ hF.nonsingular
    rcases h.covers _ (hF.inverse.act_ne hv) with ⟨r,hr,hk⟩|⟨hy,hp⟩
    · left
      refine ⟨r,hr,p+r • w,hk,?_⟩
      rw [he,add_sub_cancel_left,act_scale,hw]
    right
    refine ⟨hy,?_⟩
    rw [←hw,hG.angular,hd]
    exact hp
  have hr := rotor_push h.zero h.focus hG ho (by rw [←hd]; exact mul_self_pos.mpr hG.nonsingular)
  refine ⟨Y,⟨hr,place_closed h.closed hG,?_,?_,fun v hv => (hh v hv).imp_right And.right⟩,
    (by unfold Y act; fun_prop),fun v hv hz => (hh v hv).resolve_right (fun h' => h'.1 hz),?_,hsep.same hF⟩
  · rintro _ ⟨q,hq,rfl⟩
    have hv : vel G (place M u q) = act M (vel g q) := hG.forward q
    rw [spin,hv,he,act_wedge,hd]
    exact h.turns _ hq
  · rintro _ ⟨q,hq,rfl⟩
    obtain ⟨z,hz,hw,h₀,hK⟩ := h.through _ hq
    obtain ⟨y,e,hy,he,hw',hg⟩ := motion_place hG hz hw
    refine ⟨y,hy,hw',?_,?_⟩
    · rw [←he,hg,h₀]
    intro t
    obtain ⟨t,rfl⟩ := e.surjective t
    exact ⟨_,hK t,(hg t).symm⟩
  intro v hv hy
  let w := act (inv M) v
  have hw : act M w = v := act_inv _ _ hF.nonsingular
  have ha : ang f w = 0 := by rw [hF.inverse.angular,hv,mul_zero]
  have hh := hfar _ ha hy
  rw [handed,mul_assoc] at hh
  rw [←hw,hG.boundary,hF.boundary,act_wedge,hd]
  exact pos_of_mul_pos_right hh ht.le

theorem in_star (ho : act M p+u = 0) (hM : determinant M ≠ 0)
    {v : Plane} (hv : place M u v ∈ place M u '' K ∪ inner (place M u '' K)) :
    v ∈ Star p K := by
  rcases hv with ⟨w,hw,he⟩|hv
  · left
    have he' : act M w = act M v := add_right_cancel he
    have hh := congrArg (act (inv M)) he'
    rw [inv_act _ _ hM,inv_act _ _ hM] at hh
    exact hh ▸ hw
  right
  intro t ht hw
  apply hv t ht
  refine ⟨_,hw,?_⟩
  unfold place
  rw [show u = -act M p by exact eq_neg_of_add_eq_zero_right ho]
  ext <;> simp [act] <;> ring

theorem AxisWeb.source_local (h : AxisWeb g p K) (hf : f ∈ U) (hn : NoOrbit f)
    (hz : vel f p = 0) (he : ∀ q ∈ Star p K, vel f q = 0 → vel g q = 0)
    (htf : 0 < tr f p) (hdf : 0 < det f p) (ht : 0 < tr g p)
    (hi : ∀ q ∈ Star p K, 0 ≤ (jac g p).1.2*wedge (vel g q) (vel f q))
    (hsep : Separated f) (hfar : StrictFar f g p) : False := by
  let M := standard g p
  let u := -act M p
  have h₀ : determinant M = (jac g p).1.2 := determinant_standard _ _
  have hM : determinant M ≠ 0 := h₀.trans_ne (left_ne_zero_of_mul h.focus.offdiag.ne)
  let F := change M u f
  let G := change M u g
  have hF : Pushes M u f F := change_spec _ _ _ hM
  have hG : Pushes M u g G := change_spec _ _ _ hM
  have hp : act M p+u = 0 := add_neg_cancel _
  obtain ⟨Y,hs,hy⟩ := h.frame_spec hF hG hp h₀ ht hsep hfar
  let S := place M u '' K
  have hm : Touches F G S := by
    intro q hq
    obtain ⟨v,rfl⟩ := surj_frame hF q
    rw [hG.forward,hF.forward,act_wedge,h₀]
    exact hi _ (in_star hp hM hq)
  have hz' : vel F 0 = 0 := by have hh := (frame_zeros hF p).mpr hz; rw [hp] at hh; exact hh
  have he' : ∀ q ∈ S ∪ inner S, vel F q = 0 → vel G q = 0 := by
    intro q hq hw
    obtain ⟨v,rfl⟩ := surj_frame hF q
    exact (frame_zeros hG v).mpr (he _ (in_star hp hM hq) ((frame_zeros hF v).mp hw))
  obtain ⟨htf',hdf'⟩ := hF.eigenvalues p
  have htg := (hG.eigenvalues p).1
  rw [hp] at htf' hdf' htg
  exact hs.exclude_local hm hy (hF.regular.mpr hf) (hn.push hF) hz' he'
    (hdf'.symm ▸ hdf) (htf'.symm ▸ htf) (htg.symm ▸ ht)

end Chambers.Wheel
