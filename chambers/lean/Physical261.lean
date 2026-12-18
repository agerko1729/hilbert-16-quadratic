import Compare261
import Hyper261
import FourCycles.HyperbolicSection

/-! Exact agreement of the multiplier on the hemisphere and the
derivative of any physical affine return on the projected orbit. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers

theorem Trajectory.shift {f : Coeff} {x : ℝ → Space} (h : Trajectory f x) (a : ℝ) :
    Trajectory f (fun t => x (t+a)) := by
  refine ⟨fun _ => h.mem _,?_,fun _ => h.moving _⟩
  intro t
  have hh := (h.ode (t+a)).scomp t ((hasDerivAt_id' t).add_const a)
  rw [one_smul] at hh
  exact hh

theorem Trajectory.unique {f : Coeff} {x y : ℝ → Space} {s : ℝ}
    (hx : Trajectory f x) (hy : Trajectory f y) (he : x s = y s) : x = y := by
  have hf : ContDiff ℝ 1 (compact f) := by unfold compact radial hom; fun_prop
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    disk_compact hf.locallyLipschitz.locallyLipschitzOn
  exact ODE_solution_unique_univ (t₀:=s) (v:=fun _ => compact f)
    (s:=fun _ => disk) (fun _ => hK) (fun t => ⟨hx.ode t,hx.mem t⟩)
    (fun t => ⟨hy.ode t,hy.mem t⟩) he

theorem ClosedOrbit.minimal {f : Coeff} {x : ℝ → Space} {T U : ℝ} (hx : ClosedOrbit f x T)
    (hU : 0 < U) (hp : Function.Periodic x U) : T ≤ U := by
  by_contra! hl
  exact hU.ne' (hx.simple ⟨hU.le,hl⟩ ⟨le_rfl,hx.pos⟩ (by simpa using hp 0))

theorem ClosedOrbit.integral_eq {f : Coeff} {x y : ℝ → Space} {T V : ℝ}
    (hx : ClosedOrbit f x T) (hy : ClosedOrbit f y V)
    (he : range x = range y) (g : Space → ℝ) :
    duration (g ∘ x) T = duration (g ∘ y) V := by
  obtain ⟨a,ha⟩ : x 0 ∈ range y := he ▸ mem_range_self 0
  have hs := (hy.toTrajectory.shift a).unique hx.toTrajectory (s:=0) (by simpa using ha)
  have h' (t : ℝ) : y (t+a) = x t := congrFun hs t
  have hT : Periodic y T := by
    intro t
    have h := hx.periodic (t-a)
    rw [← h',← h',add_right_comm, sub_add_cancel] at h
    exact h
  have hV : Periodic x V := by
    intro t
    rw [← h',← h',add_right_comm,hy.periodic]
  have heq := le_antisymm (hx.minimal hy.pos hV) (hy.minimal hx.pos hT)
  subst V
  have hp : Periodic (fun t => g (y t)) T := fun t => congrArg g (hy.periodic t)
  have hh := hp.intervalIntegral_add_eq a 0
  simp only [zero_add] at hh
  simp only [duration,comp_apply]
  simp_rw [←h']
  rw [intervalIntegral.integral_comp_add_right (fun t => g (y t)),zero_add,add_comm T,hh]

theorem ClosedOrbit.image_up {f : Coeff} {z : ℝ → Space} {T : ℝ} (h : ClosedOrbit f z T) :
    Lift.up '' (range (affine ∘ z)) = range z := by
  rw [← range_comp]
  congr 1
  funext t
  exact Lift.up_affine (h.mem t) (h.interior t)

namespace Return
variable {f : Coeff}

theorem multiplier {z : ℝ → Space} {T : ℝ} (h : ClosedOrbit f z T)
    {P : ℝ → ℝ} {r : ℝ} (hP : FourCycles.ReturnAt (field f) (range (affine ∘ z)) P r) :
    deriv P r = growth f z T := by
  obtain ⟨t,ht,y,hy,hp,he,hn,hi⟩ := hP.multiplier
  let L : FourCycles.Loop (field f) := ⟨y,hy,⟨t/2,0,hn _ ⟨by linarith,by linarith⟩⟩,t,ht,hp⟩
  have hn' : ∀ s ∈ Ioo 0 L.T, L.z s ≠ L.z 0 := hn
  have hx := Lift.lift_closed L hn'
  have h' : range (Lift.liftLoop L) = range z := by
    rw [Lift.range_lift,show range L.z = _ from he,h.image_up]
  have hd := hx.integral_eq h h' (divS f)
  rw [lift_divergence L hn'] at hd
  rw [growth,←hd]
  exact hi

theorem neutral_iff_return (f : Coeff) :
    neutral f ↔ ∃ (G : Set Plane) (P : ℝ → ℝ) (r : ℝ),
      FourCycles.ReturnAt (field f) G P r ∧ deriv P r = 1 := by
  constructor
  · intro hh
    obtain ⟨z,T,hz,hg⟩ := of_neutral hh
    obtain ⟨s⟩ := FourCycles.Retention.section_exists hz.projects
    have h := s.return_at hz.projects
    exact ⟨_,_,_,h,(multiplier hz h).trans hg⟩
  · rintro ⟨_,_,_,h,hd⟩
    exact unit_implies_neutral h hd

theorem orbit_hyperbolic {Γ : Set Plane} (hf : ¬neutral f)
    (hp : (field f).PeriodicOrbit Γ) : (field f).hyperbolic Γ := by
  obtain ⟨s⟩ := FourCycles.Retention.section_exists hp
  have h := s.return_at hp
  exact ⟨_,_,h, fun hn => hf (unit_implies_neutral h hn)⟩

theorem orbit_isolated {Γ : Set Plane} (hf : ¬neutral f) (hp : (field f).PeriodicOrbit Γ) :
    Γ ∈ (field f).cycles := by
  obtain ⟨s⟩ := FourCycles.Retention.section_exists hp
  have h := s.disp_simple (orbit_hyperbolic hf hp)
  apply (s.cycle_iff_isolated hp).2
  exact (differentiableAt_of_deriv_ne_zero h).hasDerivAt.eventually_ne h

end Return
end Chambers
