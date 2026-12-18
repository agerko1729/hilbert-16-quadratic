import Boundary261
import Clock261
import Four261
import FourCycles.Disk
import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Compact trajectories preserve the equator. Closed orbit images
in the disk project to actual periodic orbits in affine time. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers

theorem Trajectory.cont {f : Coeff} {z : ℝ → Space} (h : Trajectory f z) : Continuous z :=
  continuous_iff_continuousAt.mpr (fun t => (h.ode t).continuousAt)

theorem Trajectory.height {f : Coeff} {z : ℝ → Space} (h : Trajectory f z) (s t : ℝ) :
    (z s).2 * Real.exp (duration (radial f ∘ z) s) =
    (z t).2 * Real.exp (duration (radial f ∘ z) t) := by
  let g := fun x => (z x).2 * Real.exp (duration (radial f ∘ z) x)
  have hc : Continuous (radial f ∘ z) := by
    have h' : Continuous (radial f) := by unfold radial hom; fun_prop
    exact h'.comp h.cont
  have hd (x) : HasDerivAt g 0 x := by
    have hh := (h.W x).mul (duration_deriv hc x).exp
    convert hh using 1
    dsimp [compact]
    ring
  exact is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) s t

theorem Trajectory.height_pos {f : Coeff} {z : ℝ → Space} (h : Trajectory f z)
    {s : ℝ} (hs : 0 < (z s).2) (t : ℝ) : 0 < (z t).2 := by
  have hp := mul_pos hs (Real.exp_pos (duration (radial f ∘ z) s))
  rw [h.height s t] at hp
  exact pos_of_mul_pos_left hp (Real.exp_pos _).le

theorem ClosedOrbit.interior {f : Coeff} {z : ℝ → Space} {T : ℝ}
    (h : ClosedOrbit f z T) (t : ℝ) : 0 < (z t).2 := by
  obtain ⟨s,hs⟩ := h.visits_interior
  exact h.toTrajectory.height_pos hs t

theorem Trajectory.affine_rate {f : Coeff} {z : ℝ → Space}
    (h : Trajectory f z) {t : ℝ} (hw : (z t).2 ≠ 0) :
    HasDerivAt (affine ∘ z) ((z t).2 • vel f (affine (z t))) t := by
  have hh := ((h.X t).div (h.W t) hw).prodMk ((h.Y t).div (h.W t) hw)
  convert hh using 1 <;> try rfl
  unfold compact
  rw [hom_affine hw]
  ext <;> simp <;> field_simp <;> ring

theorem Trajectory.affine_moving {f : Coeff} {z : ℝ → Space}
    (h : Trajectory f z) {t : ℝ} (hw : (z t).2 ≠ 0) :
    vel f (affine (z t)) ≠ 0 := by
  intro hj
  have he : hom f (z t).1 (z t).2 = 0 := by rw [hom_affine hw,hj,smul_zero]
  exact h.moving t (by simp [compact,radial,he])

theorem speed_of_periodic {g : ℝ → ℝ} (hc : Continuous g) (hp : ∀ t, 0 < g t)
    {T : ℝ} (hT : 0 < T) (he : Function.Periodic g T) : Speed g := by
  obtain ⟨r,_,hr⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT.le) hc.continuousOn
  refine ⟨hc, g r, hp r, fun s => ?_⟩
  obtain ⟨t,ht,heq⟩ := he.exists_mem_Ico₀ hT s
  rw [heq]
  exact hr ⟨ht.1,ht.2.le⟩

theorem ClosedOrbit.speed {f : Coeff} {z : ℝ → Space} {T : ℝ}
    (hz : ClosedOrbit f z T) : Speed (fun t => (z t).2) :=
  speed_of_periodic hz.toTrajectory.cont.snd hz.interior hz.pos
    (fun t => congrArg Prod.snd (hz.periodic t))

theorem ClosedOrbit.projects {f : Coeff} {z : ℝ → Space} {T : ℝ}
    (hz : ClosedOrbit f z T) : (field f).PeriodicOrbit (range (affine ∘ z)) := by
  let h := hz.speed
  let γ := (affine ∘ z) ∘ h.iso.symm
  have ode : (field f).Solution γ := by
    intro t
    rw [field_eval]
    have hw := (hz.interior (h.iso.symm t)).ne'
    have hh := (hz.toTrajectory.affine_rate hw).scomp t (h.backwards t)
    rw [smul_smul,inv_mul_cancel₀ hw,one_smul] at hh
    exact hh
  refine ⟨γ,ode,?_,⟨h.iso T, ?_, ?_⟩,?_⟩
  · by_contra! hn
    have he : γ = fun _ => γ 0 := funext (fun t => hn t 0)
    have hh := (ode 0).deriv
    rw [field_eval] at hh
    have h' : deriv γ 0 = 0 := by rw [he, deriv_const]
    exact hz.toTrajectory.affine_moving (hz.interior _).ne' (hh.symm.trans h')
  · rw [← h.zero]
    exact h.iso.strictMono hz.pos
  · intro t
    have hp : Function.Periodic (fun s => (z s).2) T :=
      fun t => congrArg Prod.snd (hz.periodic t)
    simp only [γ,Function.comp_apply,h.shift hp,hz.periodic (h.iso.symm t)]
  · ext p
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨h.iso.symm t,rfl⟩
    · rintro ⟨t,rfl⟩
      exact ⟨h.iso t,by simp [γ]⟩

theorem ClosedOrbit.encloses {f : Coeff} {z : ℝ → Space} {T : ℝ}
    (h : ClosedOrbit f z T) :
    ∃ p, vel f p = 0 ∧ tr f p^2 < 4*det f p ∧
      FourCycles.Surrounds (range (affine ∘ z)) p ∧
      ∀ q, vel f q = 0 → FourCycles.Surrounds (range (affine ∘ z)) q → q = p := by
  obtain ⟨a,⟨hv,hp⟩,hh,hu⟩ := FourCycles.periodic_orbit_mark h.projects
  rw [field_eval] at hv
  rw [field_trace,field_det] at hp
  exact ⟨a,hv,hp,hh,fun q hq => hu q ((field_eval _ _).trans hq)⟩

end Chambers
