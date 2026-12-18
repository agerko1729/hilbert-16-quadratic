import WheelCut261
import NoDown261

/-! Quadratic contact with a radial line at a nonstationary tangent.
Thus a counterclockwise crossing cannot be reversed by tangency. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine

variable {f : Coeff} {z : ℝ → Space} {x y : ℝ → Plane} {s t : ℝ} {p q : Plane}

theorem wedge_d (hx : HasDerivAt x p t) (hy : HasDerivAt y q t) :
    HasDerivAt (fun t => wedge (x t) (y t)) (wedge p (y t)+wedge (x t) q) t := by
  have h₁ : HasDerivAt (fun t => (x t).1) p.1 t := hx.fst
  have h₂ : HasDerivAt (fun t => (x t).2) p.2 t := hx.snd
  have h₃ : HasDerivAt (fun t => (y t).1) q.1 t := hy.fst
  have h₄ : HasDerivAt (fun t => (y t).2) q.2 t := hy.snd
  exact ((h₁.mul h₄).sub (h₂.mul h₃)).congr_deriv (by unfold wedge; ring)

theorem line_d (p : Plane) (hy : HasDerivAt y q t) :
    HasDerivAt (fun t => wedge p (y t)) (wedge p q) t := by
  simpa [wedge] using wedge_d (hasDerivAt_const t p) hy

theorem spin_d (h : Rotor f) (hz : Trajectory f z) (hp : 0 < (z t).2)
    (hs : spin f (affine (z t)) = 0) (hv : vel f (affine (z t)) = s • affine (z t)) :
    HasDerivAt (fun u => spin f (affine (z u))) (-((z t).2*s*initial f (affine (z t)))) t := by
  have hd : Differentiable ℝ (spin f) := by unfold spin vel hom wedge; fun_prop
  have ht := (hd (affine (z t))).hasFDerivAt.comp_hasDerivAt t (hz.affine_rate hp.ne')
  rw [hv,smul_smul,h.spin_turn _ _ hs] at ht
  exact ht

theorem stopped (h : Rotor f) (hz : Trajectory f z) (hp : 0 < (z t).2)
    (hs : spin f (affine (z t)) = 0) :
    deriv (fun u => spin f (affine (z u))) t ≠ 0 := by
  have hv := hz.affine_moving hp.ne'
  have hne : affine (z t) ≠ 0 := fun he => hv (he.symm ▸ h.base)
  obtain ⟨s,hs'⟩ := Equator.proportional hne hs
  have hn : s ≠ 0 := by rintro rfl; exact hv (by simpa using hs')
  rw [(spin_d h hz hp hs hs').deriv]
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hp.ne' hn) (h.rot _ hne).ne')

variable {L : Plane → ℝ} {k : ℝ}

theorem matched.zero (he : matched L q k) : L q = 0 := by
  simpa [wedge_fixed] using he.eq_of_nhds

theorem matched.rate (he : matched L (affine (z t)) k) (hz : Trajectory f z) (hp : 0 < (z t).2) :
    HasDerivAt (fun u => L (affine (z u))) ((z t).2*(k*spin f (affine (z t)))) t := by
  have hd := hz.affine_rate hp.ne'
  have hm := (line_d (affine (z t)) hd).const_mul k
  rw [wedge_scale₂] at hm
  exact (hm.congr_of_eventuallyEq (hd.continuousAt.tendsto.eventually he)).congr_deriv
    (by unfold spin; ring)

theorem matched.contact (he : matched L (affine (z t)) k) (hk : k ≠ 0)
    (h : Rotor f) (hz : Trajectory f z) (hp : 0 < (z t).2)
    (hs : spin f (affine (z t)) = 0) :
    deriv (deriv (fun u => L (affine (z u)))) t ≠ 0 := by
  let x := affine ∘ z
  let V := vel f ∘ x
  have hx (u) : HasDerivAt x ((z u).2 • V u) u := hz.affine_rate (hz.height_pos hp u).ne'
  have hV : DifferentiableAt ℝ V t :=
    (show Differentiable ℝ (vel f) by unfold vel hom; fun_prop).differentiableAt.comp t
      (hx t).differentiableAt
  have hv := wedge_d (hx t) hV.hasDerivAt
  rw [wedge_scale₁,wedge_fixed,mul_zero,zero_add] at hv
  have hn : wedge (x t) (deriv V t) ≠ 0 := by
    rw [←hv.deriv]
    exact stopped h hz hp hs
  have hc : (fun u => L (x u)) =ᶠ[𝓝 t] (fun u => k*wedge (x t) (x u)) :=
    (hx t).continuousAt.tendsto.eventually he
  have hd : deriv (fun u => k*wedge (x t) (x u)) = (fun u => k*((z u).2*wedge (x t) (V u))) := by
    funext u
    rw [((line_d (x t) (hx u)).const_mul k).deriv,wedge_scale₂]
  have hder := ((hz.W t).mul (line_d (x t) hV.hasDerivAt)).const_mul k
  simp only [Pi.mul_apply] at hder
  change deriv (deriv (fun u => L (x u))) t ≠ 0
  rw [hc.deriv.deriv_eq,hd,hder.deriv,show wedge (x t) (V t) = 0 from hs,mul_zero,zero_add]
  exact mul_ne_zero hk (mul_ne_zero hp.ne' hn)

end Chambers.Wheel
