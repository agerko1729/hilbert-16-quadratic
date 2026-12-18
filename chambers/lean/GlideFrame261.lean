import GlideTrace261

/-! Transport of a pivot, its rotating arcs and its vertices.
No normalization in the third coordinate is needed here. -/
open Set Filter Function
noncomputable section
namespace Chambers.Wheel.Rail
open Chambers.Affine
variable {f g : Coeff} {N : Network f} {p u : Plane} {M : Matrix2}
    (h : N.Pivot p) (hp : Pushes M u f g) (ho : act M p+u=0)
    (hs : 0 < determinant M*Network.sense f p)

theorem projected_frame (q : Space) (hw : q.2 ≠ 0) :
    affine (extFrame M u q) = act M (affine q) + u := by
  ext <;> simp [affine,act,ext_apply] <;> field_simp

include ho in
theorem frame_vector (q : Space) :
    (extFrame M u q).1 = act M (Sense.vector p q) := by
  rw [Sense.vector,act_sub,act_scale,ext_apply,show u = -act M p from eq_neg_of_add_eq_zero_right ho]
  simp [sub_eq_add_neg]

include hp in
theorem frame_rate (q : Space) :
    extFrame M u (compact f q) =
      ((1:ℝ) • hom g (extFrame M u q).1 (extFrame M u q).2 +
        (-radial f q) • (extFrame M u q).1, -radial f q*(extFrame M u q).2) := by
  have he := hp.action q
  change hom g (extFrame M u q).1 (extFrame M u q).2 = act M (hom f q.1 q.2) at he
  rw [he,one_smul]
  ext <;> simp [ext_apply,compact,act] <;> ring

include h hp ho hs in
theorem trace_frame : Trace N g (extFrame M u) := by
  refine ⟨(extFrame M u).continuous,fun q hq => (N.disk_mem hq).2,?_,?_⟩
  · intro q hq
    have ht := N.isSaddle hq
    rcases ht.2.2 with ht'|ht'
    · have hv := (finite_zero ht'.1.ne' ht.2.1).2
      left
      rw [projected_frame _ ht'.1.ne',hp.forward,hv,act_zero,(hp.eigenvalues _).2]
      exact ⟨ht'.1,rfl,ht'.2⟩
    have he : q = (q.1,0) := Prod.ext rfl ht'.1
    rw [he] at ht
    have ha := (Equator.data ht).2.2.1
    have hn : q.1 ≠ 0 := fun hh => by simp [hh,disk,saddle] at ht
    right
    rw [ext_apply,ht'.1,zero_smul,add_zero,hp.angular,ha,mul_zero]
    exact ⟨rfl,hp.act_ne hn,rfl⟩
  intro a b z hz
  refine ⟨one_ne_zero,?_,?_⟩
  · intro t
    have he := hp.action (z t)
    change hom g (extFrame M u (z t)).1 (extFrame M u (z t)).2 = act M (hom f (z t).1 (z t).2) at he
    rw [comp_apply,cross,he,frame_vector ho,act_wedge,Sense.wedge_speed h.zero]
    exact Node.Pair.Patch.sign_cross (by rw [mul_comm]; exact hs) (h.turning hz t)
  intro t
  refine ⟨-radial f (z t),?_⟩
  exact ((extFrame M u).hasFDerivAt.comp_hasDerivAt t (hz.orbit.ode t)).congr_deriv (frame_rate hp _)

end Chambers.Wheel.Rail