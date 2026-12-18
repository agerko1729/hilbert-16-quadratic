import SweepWeb261

/-! Transfer of the radial comparison while retaining the
horizontal line as a separating axis at infinity. -/
open Set Filter Function
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {f g F G : Coeff} {p u : Plane} {M : Matrix2} {K : Set Plane}

theorem SweepWeb.frame (h : SweepWeb g p K) (hF : Pushes M u f F) (hG : Pushes M u g G)
    (ho : act M p+u = 0) (hd : determinant M = (jac g p).1.2)
    (ht : 0 < tr g p) (hsep : Separated f) (hfar : StrictFar f g p) :
    ∃ S Y, Sweep G S ∧ Horizon F G S Y := by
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
  refine ⟨S,Y,⟨hr,place_closed h.closed hG,?_,?_,?_,fun v hv => (hh v hv).imp_right And.right⟩,
    (by unfold Y act; fun_prop),fun v hv hz => (hh v hv).resolve_right (fun h' => h'.1 hz),?_,hsep.same hF⟩
  · rintro _ ⟨q,hq,rfl⟩ hj
    rw [he] at hj
    have hq' : q = p := sub_eq_zero.mp (by by_contra hq'; exact hG.act_ne hq' hj)
    subst q
    rcases h.turns _ hq with hh|hh
    · simp [wedge,h.zero] at hh
    exact hh.2.not_gt (focus_index h.focus)
  · rintro _ ⟨q,hq,rfl⟩
    have hv : vel G (place M u q) = act M (vel g q) := hG.forward q
    rcases h.turns _ hq with hh|hh
    · left
      rw [spin,hv,he,act_wedge,hd]
      exact hh.1
    right
    refine ⟨by rw [hv,hh.1,act_zero],?_⟩
    rw [place,(hG.eigenvalues q).2]; exact hh.2
  · rintro _ ⟨q,hq,rfl⟩ hv
    have hq' : vel g q ≠ 0 := fun hn => hv (by rw [place,hG.forward,hn,act_zero])
    obtain ⟨z,hz,hw,h₀,hK⟩ := ((h.turns _ hq).resolve_right fun hh => hq' hh.1).2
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

end Chambers.Wheel
