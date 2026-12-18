import TrackExit261
import NoEscape261

/-! For quadratic fields the union of equilibrium, neutral-orbit
and directed-circuit events is already closed. -/
open Filter Set Function
open scoped Topology
noncomputable section
namespace Chambers
namespace Limit

theorem circuit_limit {ι : Type*} {l : Ultrafilter ι} {f : Coeff} {F : ι → Coeff}
    (h₁ : ¬badFinite f) (h₂ : ¬badInfinity f)
    (hf : Tendsto F l (𝓝 f)) (hc : ∀ᶠ n in (l:Filter ι), circuit (F n)) :
    circuit f := by
  apply cycle_of_limits (P:=limiting l F) h₁ h₂
    (fun _ h => (h.ends hf (finite_fixed h₁ h₂)).2)
    (fun _ hx _ hp h => successor_connection h₁ h₂ hf hx hp h)
  have hh : ∀ᶠ n in (l:Filter ι), ∃ z, connection (F n) z := by
    filter_upwards [hc] with n hn
    obtain ⟨N⟩ := network_of_circuit hn
    obtain ⟨p,hp⟩ := N.inhabit
    obtain ⟨q,z,hz⟩ := N.leaves hp
    exact ⟨z,N,p,q,hz⟩
  obtain ⟨z,hz⟩ := hh.choice
  obtain ⟨x,_,hx⟩ := Solution.extract (hz.mono fun _ h => h.trajectory.solution) hf
  exact ⟨x,z,hz,hx⟩

theorem no_circuit_near {f : Coeff} (h₁ : ¬badFinite f) (h₂ : ¬badInfinity f)
    (hc : ¬circuit f) : ∀ᶠ g in 𝓝 f, ¬circuit g := by
  apply Filter.mem_iff_ultrafilter.mpr
  intro l hl
  exact Ultrafilter.eventually_not.mpr (fun hh => hc
    (circuit_limit h₁ h₂ (tendsto_id.mono_left hl) hh))

end Limit

theorem regular_iff (f : Coeff) : f ∈ U ↔ f ∉ events := by
  refine ⟨no_event,fun h => mem_of_eventually ?_⟩
  have h₁ := fun hh => h (.inl hh)
  have h₂ := fun hh => h (.inr (.inl hh))
  have h₃ := fun hh => h (.inr (.inr (.inr hh)))
  filter_upwards [equilibrium_hyperbolicity_persists h₁ h₂,Capture.nonneutral_near h,
    Limit.no_circuit_near h₁ h₂ h₃] with g hg hn hc
  rintro (he|he|he|he)
  · exact hg.1 he
  · exact hg.2 he
  · exact hn he
  · exact hc he

theorem discriminant_eq : discriminant = events := by
  ext g
  exact not_iff_not.mp (regular_iff g)

theorem closed_events : IsClosed events := by rw [← discriminant_eq]; exact isClosed_closure

end Chambers
