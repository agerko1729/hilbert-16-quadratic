import Physical261
import Leading261
import FourCycles.Main

/-! Count images of compact periodic trajectories. A trajectory on U
is automatically isolated. Transfer the upstream bounds for limit
cycles *after* proving this implication. -/
open Set
noncomputable section
namespace Chambers

def sphereOrbits (f : Coeff) : Set (Set Space) :=
  {G | ∃ (z : ℝ → Space) (T : ℝ), ClosedOrbit f z T ∧ range z = G}

def liftSet (G : Set Plane) : Set Space := Lift.up '' G

theorem liftSet_inj : Function.Injective liftSet := by
  intro u v h
  have he : Lift.up '' u = Lift.up '' v := h
  ext p
  have hp := iff_of_eq (congrArg (fun s : Set Space => Lift.up p ∈ s) he)
  simpa [Lift.up_inj.eq_iff] using hp

theorem nonneutral {f : Coeff} (hf : f ∈ U) : ¬ neutral f :=
  fun hh => no_event hf (.inr (.inr (.inl hh)))

theorem sphere_eq_liftSet {f : Coeff} (h : ¬neutral f) :
    sphereOrbits f = liftSet '' (field f).cycles := by
  ext G
  constructor
  · rintro ⟨z,T,hz,rfl⟩
    exact ⟨_,Return.orbit_isolated h hz.projects,hz.image_up⟩
  · rintro ⟨Γ,hp,rfl⟩
    exact Lift.of_periodic hp.1

theorem sphere_count_eq {f : Coeff} (h : ¬neutral f) :
    (sphereOrbits f).encard = (field f).cycles.encard := by
  rw [sphere_eq_liftSet h, liftSet_inj.encard_image]

theorem sphere_bound {f : Coeff} (hf : f ∈ U) :
    (sphereOrbits f).encard ≤ 4 ∧
      ((sphereOrbits f).encard = 4 → FourCycles.ThreeOne (field f)) := by
  rw [sphere_count_eq (nonneutral hf)]
  exact (FourCycles.theorem_1_1 (field f)).2

theorem sphere_finite {f : Coeff} (hf : f ∈ U) : (sphereOrbits f).Finite := by
  exact Set.encard_ne_top_iff.mp (ne_top_of_le_ne_top (by decide) (sphere_bound hf).1)

theorem mark_bounds (f : Coeff) :
    (field f).marks.encard ≤ 2 ∧ ∀ p, ((field f).nest p).encard ≤ 3 :=
  ⟨FourCycles.at_most_two_nests (field f),(FourCycles.theorem_1_1 (field f)).1⟩

end Chambers
