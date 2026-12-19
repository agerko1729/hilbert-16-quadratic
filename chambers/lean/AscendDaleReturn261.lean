import AscendMixedTrap261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky.Flight
open FourCycles (Params)
variable {p : Params} (u : Flight p) {v : Space} {z : ℝ → Space}

theorem boundary_start (hf : (Limit.fixed (model p)).Finite) (hz : Solution ((-1:ℝ) • model p) z)
    (hc : ∀ t, z t∈closure u.inside) (h₀ : z 0∉u.inside) :
    Tendsto z atTop (𝓝 west) ∨ Tendsto z atTop (𝓝 u.b) := by
  by_cases hp : 0<(z 0).2
  · obtain ⟨a,ha⟩ := (u.inside_limit (hc _) (hz.mem _) hp).resolve_left h₀
    have hs := (Limit.reverse_solution (u.arc.orbit.solution.shift a)).unique hz (s:=0) (by simpa using ha)
    rw [←hs]
    exact .inl (u.arc.start.comp (tendsto_atBot_add_const_right _ _ tendsto_neg_atTop_atBot))
  have hw : ∀ t, (z t).2=0 := by
    intro t
    apply le_antisymm _ (hz.mem t).2
    by_contra! ht
    by_cases hz' : compact ((-1:ℝ) • model p) (z 0)=0
    · rw [hz.const_of_zero hz'] at ht
      exact hp ht
    exact hp ((hz.trajectory hz').height_pos ht 0)
  have he : ∀ v∈Limit.omega z, v.2=0 := Wheel.omega_sub
    (isClosed_eq continuous_snd continuous_const) (Eventually.of_forall hw)
  obtain ⟨a,ha,hz',ht⟩ := Limit.end_eq hz (Limit.equator_end hz (by rwa [Limit.fixed_reverse]) he)
  have h₁ := isClosed_closure.mem_of_tendsto ht (Eventually.of_forall hc)
  have h₂ : a.2=0 := (isClosed_eq continuous_snd continuous_const).mem_of_tendsto ht (Eventually.of_forall hw)
  rw [smul_compact,neg_one_smul,neg_eq_zero] at hz'
  rcases u.fixed_cap h₁ h₂ ha hz' with rfl|rfl
  · exact .inl ht
  exact .inr ht

end Chambers.Bautin.Sky.Flight
