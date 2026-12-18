import Variation261
import Lift261
import FourCycles.ReturnMultiplier
import FourCycles.CycleIsolation

/-! The first transversal return is taken along physical trajectories.
The divergence integral is unchanged under the change of clock and
the central projection, since the height is periodic. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers
namespace Return
open FourCycles (Loop)
variable {f : Coeff}

theorem radial_zero {z : ℝ → Space} {T : ℝ} (h : ClosedOrbit f z T) :
    duration (radial f ∘ z) T = 0 := by
  have he : z T = z 0 := by simpa using h.periodic 0
  have ha := h.toTrajectory.height T 0
  rw [he] at ha
  have hb := mul_left_cancel₀ (h.interior 0).ne' ha
  simpa [duration] using Real.exp_injective hb

theorem lift_divergence (L : Loop (field f))
    (hn : ∀ t ∈ Ioo 0 L.T, L.z t ≠ L.z 0) :
    duration (divS f ∘ Lift.liftLoop L) ((Lift.clock L).iso L.T) =
      duration ((field f).trace ∘ L.z) L.T := by
  let x := Lift.liftLoop L
  let h := Lift.clock L
  have hs := Lift.lift_closed L hn
  have cx : Continuous x := hs.toTrajectory.cont
  have c₁ : Continuous (divS f ∘ x) := (smooth_divS f).comp cx
  have cr : Continuous (radial f ∘ x) := by
    apply Continuous.comp _ cx
    unfold radial hom
    fun_prop
  have ce : Continuous ((field f).trace ∘ L.z) := by
    have cc : Continuous ((field f).trace) := by
      unfold FourCycles.Field.trace FourCycles.Poly.dx FourCycles.Poly.dy
      fun_prop
    exact cc.comp L.continuous
  let D := fun t => duration (divS f ∘ x) (h.iso t) +
    4*duration (radial f ∘ x) (h.iso t) - duration ((field f).trace ∘ L.z) t
  have hd (t : ℝ) : HasDerivAt D 0 t := by
    have d₁ := (duration_deriv c₁ (h.iso t)).comp t (h.deriv t)
    have d₂ := (duration_deriv cr (h.iso t)).comp t (h.deriv t)
    have d := (d₁.add (d₂.const_mul 4)).sub (duration_deriv ce t)
    convert! d using 1
    have ex : x (h.iso t) = Lift.up (L.z t) := by simp [x,Lift.liftLoop]
    simp only [comp_apply,ex,field_trace]
    have hw : (Lift.up (L.z t)).2 ≠ 0 := by rw [Lift.height]; exact inv_ne_zero (Lift.speed_pos _).ne'
    rw [divS_affine _ hw,Lift.height,Lift.affine_up]
    field_simp [(Lift.speed_pos _).ne']; ring
  have hh := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) L.T 0
  have h₀ : D 0 = 0 := by simp [D,h.zero,duration]
  rw [h₀] at hh
  unfold D at hh
  rw [radial_zero hs,mul_zero,add_zero,sub_eq_zero] at hh
  exact hh

theorem unit_implies_neutral {Γ : Set Plane} {P : ℝ → ℝ} {r : ℝ}
    (h : FourCycles.ReturnAt (field f) Γ P r) (he : deriv P r = 1) : neutral f := by
  obtain ⟨T,hT,z,hz,hp,_,hn,hi⟩ := h.multiplier
  let L : Loop (field f) := ⟨z,hz,⟨T/2,0,hn _ ⟨by linarith,by linarith⟩⟩,T,hT,hp⟩
  have hne : ∀ t ∈ Ioo 0 L.T, L.z t ≠ L.z 0 := hn
  apply to_neutral (Lift.lift_closed L hne)
  rw [growth,lift_divergence L hne]
  exact hi.symm.trans he

theorem hyperbolic {Γ : Set Plane} {P : ℝ → ℝ} {r : ℝ} (hf : f ∈ U)
    (h : FourCycles.ReturnAt (field f) Γ P r) :
    0 < deriv P r ∧ deriv P r ≠ 1 :=
  ⟨h.deriv_pos, fun he => no_event hf (.inr (.inr (.inl (unit_implies_neutral h he))))⟩
end Return
end Chambers
