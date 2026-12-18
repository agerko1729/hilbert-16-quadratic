import Equilibrium261
import Track261
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! The angular speed is an odd trigonometric polynomial. Its primitive
on the circle increases strictly along every regular boundary trajectory. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers

def primitive (f : Coeff) (z : Space) : ℝ :=
  f 9 * z.1.2 + ((f 11-f 4-f 9)/3)*z.1.2^3 +
  f 5 * z.1.1 - ((f 10-f 3+f 5)/3)*z.1.1^3

theorem continuous_primitive (f : Coeff) : Continuous (primitive f) := by
  unfold primitive
  fun_prop

theorem Trajectory.boundary_rate {f : Coeff} {z : ℝ → Space}
    (hz : Trajectory f z) (t : ℝ) (hw : (z t).2 = 0) :
    HasDerivAt (primitive f ∘ z) (ang f (z t).1 ^ 2) t ∧ 0 < ang f (z t).1 ^ 2 := by
  let p := (z t).1
  have he : z t = (p,0) := Prod.ext rfl hw
  have hp : p.1^2 + p.2^2 = 1 := by simpa [he] using (hz.mem t).1
  have hc : compact f (z t) = ((-p.2 * ang f p, p.1 * ang f p),0) := by
    rw [he,boundary_vector hp]
  have hn : ang f p ≠ 0 := by
    intro h
    apply hz.moving t
    rw [hc,h]
    simp
  refine ⟨?_, sq_pos_of_ne_zero hn⟩
  have hx := hz.X t
  have hy := hz.Y t
  rw [hc] at hx hy
  have h₁ := hy.const_mul (f 9)
  have h₂ := (hy.pow 3).const_mul ((f 11-f 4-f 9)/3)
  have h₃ := hx.const_mul (f 5)
  have h₄ := (hx.pow 3).const_mul ((f 10-f 3+f 5)/3)
  have hh := (((h₁.add h₂).add h₃).sub h₄)
  convert hh using 1 <;> try rfl
  rw [he]
  dsimp only
  have hv : ang f p =
      (f 9 + (f 11-f 4-f 9)*p.2^2)*p.1 - (f 5-(f 10-f 3+f 5)*p.1^2)*p.2 := by
    unfold ang hom
    dsimp only
    linear_combination (f 9 * p.1 - f 5*p.2) * hp
  rw [hv]
  ring

theorem Trajectory.boundary_increase {f : Coeff} {z : ℝ → Space}
    (hz : Trajectory f z) (hb : ∀ t, (z t).2 = 0) : StrictMono (primitive f ∘ z) := by
  apply strictMono_of_deriv_pos
  intro t
  obtain ⟨hd,hp⟩ := hz.boundary_rate t (hb t)
  rwa [hd.deriv]

theorem ClosedOrbit.visits_interior {f : Coeff} {z : ℝ → Space} {T : ℝ}
    (h : ClosedOrbit f z T) : ∃ t, 0 < (z t).2 := by
  by_contra! hn
  exact h.no_increase _ (h.toTrajectory.boundary_increase
    (fun t => le_antisymm (hn t) (h.mem t).2))

end Chambers
