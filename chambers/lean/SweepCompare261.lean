import SweepFrame261
import SweepExclude261

/-! Three-direction comparison including affine saddles. -/
open Set
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {f g : Coeff} {p : Plane} {K : Set Plane}

theorem SweepWeb.source_excluded (h : SweepWeb g p K) (hf : f ∈ U) (hn : NoOrbit f)
    (he : zeros g = zeros f) (ht : 0 < tr g p) (ho : OrderedFocus f g p)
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
  have he' : zeros G = zeros F := by
    ext q
    obtain ⟨v,rfl⟩ := surj_frame hF q
    rw [frame_zeros hG,frame_zeros hF,he]
  obtain ⟨S,Y,hs,hy⟩ := h.frame hF hG hp h₀ ht hsep hfar
  have hi : Inward F G := by
    intro q
    obtain ⟨v,rfl⟩ := surj_frame hF q
    rw [hG.forward,hF.forward,act_wedge,h₀]
    exact nonneg_of_mul_nonneg_right (by rw [←mul_assoc]; exact ho.turn v) ht
  obtain ⟨htf,hdf⟩ := hF.eigenvalues p
  have htg := (hG.eigenvalues p).1
  rw [hp] at htf hdf htg
  exact hs.excluded hi hy (hF.regular.mpr hf) (hn.push hF) he'
    (hdf.symm ▸ ho.index) (htf.symm ▸ pos_of_mul_pos_left ho.stability ht.le) (htg.symm ▸ ht)

theorem Compare.sweep (h : Compare f g) (ht : angularTag g = 3)
    (ha : ang g (1,0) = 0) (hb : Chambers.turn g (1,0)*radial g ((1,0),0) ≤ 0)
    (hsep : Separated f) (hs : ∀ p, vel g p = 0 → Node.Focus (jac g p) → StrictFar f g p) : g ∈ U := by
  apply (regular_iff _).mpr
  rintro (he|he|⟨z,T,hz,_⟩|he)
  · exact h.affine he
  · exact h.infinity he
  · exact h.no_orbit _ _ hz
  obtain ⟨N⟩ := network_of_circuit he
  obtain ⟨p,hp⟩ := N.pivot_of_three h.infinity (fun p hp hd => h.affine ⟨p,hp,.inl hd⟩) ht
  obtain ⟨K,hK⟩ := network_sweep hp (N.away_node (by simp) ha hb)
  have ho := h.focus p hK.zero hK.focus
  have hh := hs p hK.zero hK.focus
  rcases lt_or_gt_of_ne (right_ne_zero_of_mul ho.stability.ne') with hv|hv
  · exact hK.neg.source_excluded ((neg_U f).mpr h.regular) h.vacant.neg (by rw [neg_knots,neg_knots,h.fixed])
      (by rw [Node.neg_tr]; exact neg_pos.mpr hv) ho.neg hsep.neg hh.neg
  exact hK.source_excluded h.regular h.vacant h.fixed hv ho hsep hh

end Chambers.Wheel
