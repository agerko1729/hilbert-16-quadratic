import AscendSingle261

/-! A negative scalar in the opposite-root chart combines with
the initial reflection to give a direct change to the reversed model. -/
open Set
noncomputable section
namespace Chambers.Ascend
open Chambers.Affine
open Offset (Raw)
open Bautin (model)
variable {p : Raw} (w : (Tests.chart p).Roots)

theorem scale_push {M : Matrix2} {f g : Coeff} (h : Pushes M 0 f g) (a : ℝ) :
    Pushes M 0 (a • f) (a • g) := by
  apply Binest.push_vel h.nonsingular
  intro z
  rw [vel,vel,smul_hom,smul_hom,act_scale]
  exact congrArg (a • ·) (h.forward z)

theorem reversed_model (hb : w.change.scale<0) (hf : p.make∈U) :
    JoinedIn U (reflect p.make) (-(model w.params)) := by
  have h : Affine.determinant (matrix w)<0 := by
    change w.change.scale*w.s⁻¹-0*0<0
    simpa using mul_neg_of_neg_of_pos hb (inv_pos.mpr w.hs)
  have hp : Pushes (matrix w) 0 ((-w.change.scale) • p.make) (-(model w.params)) := by
    simpa only [neg_smul,one_smul] using scale_push (push_model w) (-1)
  have ht := scale_push (mirror_push (reflect p.make)) (-w.change.scale)
  rw [reflect_twice] at ht
  have hm := ht.comp hp
  have hs := joined_scale ((reflect_U p.make).mpr hf) (neg_pos.mpr hb)
  exact hs.trans (hm.joined (by
    rw [det_comp]
    exact mul_pos_of_neg_of_neg h (by norm_num [mirror2,Affine.determinant,wedge])) hs.target_mem)

theorem rect_down {g : Coeff} {n : Plane} (hr : Chart.Rect g) (hg : (g,n)∈Bautin.Lane) :
    let p := Tests.down (Binest.raw g)
    p.make=reflect g ∧ (p.make,flipY n)∈fired ∧ 0<(flipY n).2 := by
  let p := Tests.down (Binest.raw g)
  have hs : p.make=reflect g := by
    rw [←Binest.make_raw hr]
    funext i
    fin_cases i <;> simp [p,Tests.down,Binest.raw,Raw.make,reflect]
  have hf := lane_fired hg
  rw [←hs] at hf
  refine ⟨hs,hf,?_⟩
  have hw := hg.2.2.1
  change (jac g n).1.2<0 at hw
  rw [←Binest.make_raw hr] at hw
  simpa [jac,Raw.make,flipY] using hw

end Chambers.Ascend
