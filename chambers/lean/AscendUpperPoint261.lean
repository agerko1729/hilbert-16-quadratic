import AscendUpperPeriod261
import Exit261
import Height261

/-! Limits of individual periodic points, even when the limiting
orbit is neutral. The fixed-point alternative is a weak mark. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Limit
variable {ι : Type*} {l : Ultrafilter ι} {F : ι → Coeff} {f : Coeff} {P : ι → Plane}

theorem periodic_within {S : Set Space} (hS : IsClosed S) (hf : Tendsto F l (𝓝 f)) (hs : SimpleZeros f)
    (hi : ¬badInfinity f) (hc : ¬∃ N : Network f, N.knots⊆S)
    (hp : ∀ᶠ i in (l:Filter ι), ∃ G, (field (F i)).PeriodicOrbit G ∧ P i∈G ∧ Lift.up '' G⊆S) :
    ∃ m, Tendsto P l (𝓝 m) ∧ ((vel f m=0 ∧ tr f m=0) ∨
      ∃ G, (field f).PeriodicOrbit G ∧ m∈G) := by
  have he : ∀ᶠ i in (l:Filter ι), ∃ z T, ClosedOrbit (F i) z T ∧ z 0=Lift.up (P i) ∧ ∀ t, z t∈S := by
    filter_upwards [hp] with i hh
    obtain ⟨G,hG,hP,hg⟩ := hh
    obtain ⟨z,T,hz,hr⟩ := Lift.of_periodic hG
    have hv : Lift.up (P i) ∈ range z := by rw [hr]; exact mem_image_of_mem _ hP
    obtain ⟨t,ht⟩ := hv
    refine ⟨_,T,hz.shift t,by simpa using ht,fun s => hg ?_⟩
    rw [←hr];exact mem_range_self _
  obtain ⟨z,hz⟩ := he.choice
  obtain ⟨T,hT⟩ := hz.choice
  obtain ⟨D,hD⟩ := period_within hs hi hS hc
  have hc' := hT.mono (fun _ h => h.1)
  have hb : ∀ᶠ i in (l:Filter ι), T i∈Icc 0 D := by
    filter_upwards [hT,hf.eventually hD] with i h h' using ⟨h.1.pos.le,(h' _ _ h.1 h.2.2).le⟩
  obtain ⟨x,hx,hx'⟩ := Solution.extract (hc'.mono fun _ h => h.toTrajectory.solution) hf
  have hr (he : 0<(x 0).2) : Tendsto P l (𝓝 (affine (x 0))) := by
    refine ((Ridge.affine_cont he).tendsto.comp (hx' 0)).congr' ?_
    filter_upwards [hT] with i hi
    simp only [Function.comp_apply,hi.2.1,Lift.affine_up]
  by_cases he : weak f (x 0)
  · exact ⟨_,hr he.2.1,.inl ⟨(finite_zero he.2.1.ne' he.1.2).2,he.2.2.2⟩⟩
  have hm := not_stationary_local (fun h => simple_coordinates hs hi ⟨hx.mem 0,h⟩ he)
    hf hc' (hb.mono fun _ h => h.2) hx hx'
  obtain ⟨_,hP⟩ := closed_of_limit hf hc' hb hm hx'
  exact ⟨_,hr (hP.interior 0),.inr ⟨_,hP.projects,mem_range_self 0⟩⟩

end Chambers.Limit
