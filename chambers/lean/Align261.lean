import AffinePath261
import Direct261

/-! Normalize a definite projection of the homogeneous pair without
changing the chamber. -/
open Set
noncomputable section
namespace Chambers

theorem align_direct {a b : ℝ} {f : Coeff} (h : Direct a b f) (hf : f ∈ U) :
    ∃ g, Direct 1 0 g ∧ JoinedIn U f g := by
  let M : Affine.Matrix2 := ((a,-b),(b,a))
  have hp : (a,b) ≠ (0 : Plane) := by
    intro he
    have ha : a = 0 := congrArg Prod.fst he
    have hb : b = 0 := congrArg Prod.snd he
    have ht := h ((0,0),1) (by simp)
    simp [ha,hb,projection] at ht
  have hm : 0 < Affine.determinant M := by
    have hh := Affine.sq_pos hp
    unfold Affine.determinant Affine.wedge M Affine.sq at *
    linarith only [hh]
  refine ⟨Affine.change M 0 f,?_,Affine.joined_change hm _ hf⟩
  intro z hz
  obtain ⟨p,rfl⟩ := (Affine.ext_right M 0 hm.ne').surjective z
  have hpn : p ≠ 0 := by rintro rfl; exact hz (map_zero _)
  change 0 < projection 1 0 (Affine.pairH _ (Affine.extFrame M 0 p))
  rw [(Affine.change_spec M 0 f hm.ne').action]
  simpa [M,Affine.act,Affine.pairH,projection] using h p hpn

end Chambers
