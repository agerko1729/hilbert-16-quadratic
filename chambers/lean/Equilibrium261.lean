import Problem261
import Jac261
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! At an equilibrium we compute the tangent determinant from the
derivative augmented by the identity on the normal. -/
open Set
noncomputable section
namespace Chambers

theorem hom_affine {f : Coeff} {z : Space} (hw : z.2 ≠ 0) :
    hom f z.1 z.2 = z.2^2 • vel f (affine z) := by
  have hh := hom_scale f (affine z) 1 z.2
  have he : (z.2 * (affine z).1, z.2 * (affine z).2) = z.1 := by
    apply Prod.ext <;> dsimp [affine] <;> field_simp
  rw [he,mul_one] at hh
  exact hh

theorem finite_zero {f : Coeff} {z : Space} (hw : z.2 ≠ 0)
    (he : compact f z = 0) : hom f z.1 z.2 = 0 ∧ vel f (affine z) = 0 := by
  have hr : radial f z = 0 := by
    have r := congrArg Prod.snd he
    change -radial f z*z.2 = 0 at r
    exact neg_eq_zero.mp ((mul_eq_zero.mp r).resolve_right hw)
  have hh : hom f z.1 z.2 = 0 := by
    have h := congrArg Prod.fst he
    simpa [compact,hr] using h
  refine ⟨hh, ?_⟩
  rw [hom_affine hw] at hh
  exact (smul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hw)

theorem boundary_vector {f : Coeff} {p : Plane} (hp : p.1^2 + p.2^2 = 1) :
    compact f (p,0) = ((-p.2 * ang f p, p.1 * ang f p),0) := by
  unfold compact radial ang
  apply Prod.ext
  · apply Prod.ext
    · dsimp only
      linear_combination -(hom f p 0).1 * hp
    · dsimp only
      linear_combination -(hom f p 0).2 * hp
  · dsimp only
    ring

theorem boundary_zero {f : Coeff} {p : Plane} (hp : p.1^2 + p.2^2 = 1)
    (he : compact f (p,0) = 0) : p ≠ 0 ∧ ang f p = 0 := by
  have hv : p ≠ 0 := by intro h; simp [h] at hp
  refine ⟨hv, ?_⟩
  have h₁ := congrArg (fun z : Space => z.1.1) he
  have h₂ := congrArg (fun z : Space => z.1.2) he
  dsimp [compact] at h₁ h₂
  unfold ang
  linear_combination p.1*h₂ - p.2*h₁

namespace Lyap

theorem euler_homD (f : Coeff) (z : Space) : homD f z z = (2:ℝ) • hom f z.1 z.2 := by
  ext <;> simp [homD,hom] <;> ring

theorem jac_affine {f : Coeff} {z : Space} (hd : z ∈ disk) (hw : z.2 ≠ 0)
    (he : compact f z = 0) : jacDet f z = z.2^2 * det f (affine z) := by
  have hh := (finite_zero hw he).1
  have hr : radial f z = 0 := by simp [radial,hh]
  have hj : compactD f z z = 0 := by simp [compactD,radD,euler_homD,hh,hr]
  have formula (u : Space) :
      jac f z u = (homD f z u, 0) + (dot z u - radD f z u) • z := by
    rw [jac, hj, sub_zero, compactD,hr,zero_smul,sub_zero,sub_smul]
    abel
  have basis := vol_jac f z e₁ e₂ z
  rw [jac_normal f z hd, formula, formula] at basis
  have hv : vol e₁ e₂ z = z.2 := by simp [vol,cross,dot,e₁,e₂]
  rw [hv] at basis
  have alter (u v : Plane) (a b : ℝ) :
      vol ((u,0)+a • z) ((v,0)+b • z) z = (u.1*v.2-u.2*v.1)*z.2 := by
    simp [vol,cross,dot]
    ring
  rw [alter] at basis
  rw [← mul_right_cancel₀ hw basis]
  simp [homD,det,e₁,e₂,affine]
  field_simp

theorem jac_infinity {f : Coeff} {p : Plane} (hd : (p,(0:ℝ)) ∈ disk) :
    jacDet f (p,0) = -radial f (p,0) * turn f p := by
  have hp : p.1^2 + p.2^2 = 1 := by simpa using hd.1
  let u : Space := ((-p.2,p.1),0)
  have ha : dot (p,0) u = 0 := by simp [dot,u]; ring
  have hb : dot (p,0) e₃ = 0 := by simp [dot,e₃]
  have basis := vol_jac f (p,0) u e₃ (p,0)
  rw [jac_normal f _ hd, jac_tangent _ _ _ ha, jac_tangent _ _ _ hb] at basis
  have hv : vol u e₃ (p,0) = 1 := by simp [vol,cross,dot,u,e₃]; nlinarith only [hp]
  rw [hv,mul_one] at basis
  have alter (s t : Plane) (a b r : ℝ) :
      vol ((s,0)-a • (p,0)-r • u) ((t,0)-b • (p,0)-r • e₃) (p,0) =
        -r * (p.1*s.2-p.2*s.1-r) := by
    simp [vol,cross,dot,u,e₃]
    linear_combination r^2 * hp
  rw [← basis, compactD,compactD,alter]
  congr 1
  simp [homD,radial,hom,turn,u]
  ring

theorem jac_ne_zero {f : Coeff} (hf : ¬badFinite f) (hi : ¬badInfinity f) :
    ∀ z ∈ disk, compact f z = 0 → jacDet f z ≠ 0 := by
  rintro ⟨p,w⟩ hd he
  by_cases h : w = 0
  · subst w
    rw [jac_infinity hd]
    obtain ⟨hne,hz⟩ := boundary_zero (by simpa using hd.1) he
    have ht : turn f p ≠ 0 := fun h' => hi ⟨p,hne,hz,Or.inr h'⟩
    have hr : radial f (p,0) ≠ 0 := by
      intro hh
      have h' := congrArg Prod.fst he
      have hh' : hom f p 0 = 0 := by simpa [compact,hh] using h'
      exact hi ⟨p,hne,hz,Or.inl hh'⟩
    exact mul_ne_zero (neg_ne_zero.mpr hr) ht
  · rw [jac_affine hd h he]
    apply mul_ne_zero (pow_ne_zero _ h)
    intro hh
    exact hf ⟨affine (p,w), (finite_zero (z:=(p,w)) h he).2, Or.inl hh⟩

end Lyap
end Chambers
