import Sections261
import Retain261
import CompactCycles261

/-! Local upper bound for the number of closed orbits. Compactness
reduces every nearby periodic image to the transverse section of one
of the finitely many base images. Fiberwise uniqueness there rules out
both additional orbits and unit multipliers. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Capture
variable {f g : Coeff}

/-- A physical orbit of the base field and a sufficiently small tube
it captures for nearby coefficients. -/
theorem tube (hn : ¬neutral f) (i : (field f).cycles) :
    ∃ W : Set Plane, IsOpen W ∧ i.val ⊆ W ∧ ∀ᶠ g in 𝓝 f,
      ∃ j : (field g).cycles, (field g).hyperbolic j.val ∧
        ∀ G, (field g).PeriodicOrbit G → (G ∩ W).Nonempty → G = j.val := by
  obtain ⟨W,hW,hi,hh⟩ := uniform (Return.orbit_hyperbolic hn i.2.1) i.2.1
    isOpen_univ (subset_univ _)
  refine ⟨W,hW,hi,?_⟩
  filter_upwards [(Affine.physical_params.tendsto f).eventually hh] with g hg
  rw [FourCycles.Flow.field_coefficients] at hg
  obtain ⟨G,hG,hΓ,_,hu⟩ := hg
  exact ⟨⟨G,hG⟩,hΓ,hu⟩

theorem nonneutral_of_hyperbolic (h : ∀ G, (field g).PeriodicOrbit G → (field g).hyperbolic G) :
    ¬neutral g := by
  rw [Return.neutral_iff_return]
  rintro ⟨G,P,r,hP,h₁⟩
  obtain ⟨Q,s,hQ,hn⟩ := h G hP.periodic
  exact hn ((hQ.deriv_eq hP).trans h₁)

theorem from_capture (hn : ¬neutral f)
    (hcap : ∀ S : Set Space, (∀ z T, ClosedOrbit f z T → ∃ t, S ∈ 𝓝 (z t)) →
      ∀ᶠ g in 𝓝 f, ∀ z T, ClosedOrbit g z T → ∃ t, z t ∈ S) :
    ∀ᶠ g in 𝓝 f, ¬neutral g ∧ (sphereOrbits g).encard ≤ (sphereOrbits f).encard := by
  classical
  let C := (field f).cycles
  have : Finite C := (Affine.cycles_finite f).to_subtype
  choose W hW hsub he using tube hn
  let W' := ⋃ i : C, W i
  let S := affine ⁻¹' W'
  have hS : ∀ z T, ClosedOrbit f z T → ∃ t, S ∈ 𝓝 (z t) := by
    intro z T hz
    let i : C := ⟨range (affine ∘ z),Return.orbit_isolated hn hz.projects⟩
    have hv : affine (z 0) ∈ W' := mem_iUnion_of_mem i (hsub i (mem_range_self 0))
    have ht := (hz.interior 0).ne'
    have hc : ContinuousAt affine (z 0) := by unfold affine; fun_prop
    exact ⟨0,hc.preimage_mem_nhds ((isOpen_iUnion hW).mem_nhds hv)⟩
  filter_upwards [eventually_all.mpr he,hcap S hS] with g hg hcap'
  choose j hj hk using hg
  have hits (G) (hG : (field g).PeriodicOrbit G) : ∃ i, G = (j i).val := by
    obtain ⟨z,T,hz,hr⟩ := Lift.of_periodic hG
    obtain ⟨t,ht⟩ := hcap' _ _ hz
    obtain ⟨u,hu,hu'⟩ := hr.subset (mem_range_self t)
    change affine (z t) ∈ ⋃ i, W i at ht
    rw [←hu',Lift.affine_up] at ht
    obtain ⟨i,hi⟩ := mem_iUnion.mp ht
    exact ⟨i,hk i G hG ⟨u,hu,hi⟩⟩
  have hneutral : ¬neutral g := nonneutral_of_hyperbolic (by
    intro G hG
    obtain ⟨i,rfl⟩ := hits G hG
    exact hj i)
  refine ⟨hneutral,?_⟩
  rw [sphere_count_eq hn,sphere_count_eq hneutral]
  have hsurj : Surjective j := by
    intro G
    obtain ⟨i,he⟩ := hits _ G.2.1
    exact ⟨i,Subtype.ext he.symm⟩
  choose J hJ using hsurj
  exact ENat.card_le_card_of_injective (show LeftInverse j J from hJ).injective

/-- At an event-free field every sufficiently nearby periodic orbit
is hyperbolic, and no additional orbit is present. -/
theorem stable (hf : f ∉ events) :
    ∀ᶠ g in 𝓝 f, ¬neutral g ∧ (sphereOrbits g).encard ≤ (sphereOrbits f).encard := by
  have h₁ := fun h => hf (.inl h)
  have h₂ := fun h => hf (.inr (.inl h))
  have hn := fun h => hf (.inr (.inr (.inl h)))
  have hc := fun h => hf (.inr (.inr (.inr h)))
  exact from_capture hn (fun _ => Limit.capture h₁ h₂ hc)

theorem nonneutral_near (hf : f ∉ events) : ∀ᶠ g in 𝓝 f, ¬neutral g :=
  (stable hf).mono fun _ h => h.1

theorem upper : Affine.UpperEverywhere :=
  fun _ hf => (stable (no_event hf)).mono fun _ h => h.2

theorem count_constant : IsLocallyConstant (fun f : U => (sphereOrbits f.val).encard) :=
  Affine.upper_iff_constant.mp upper

theorem mark_constant {p : Plane} (hf : f ∈ U) (hp : vel f p = 0) :
    ∀ᶠ v : Coeff × Plane in 𝓝 (f,p), vel v.1 v.2 = 0 →
      Affine.sizes v.1 v.2 = Affine.sizes f p :=
  (upper f hf).mark hf hp

end Chambers.Capture
