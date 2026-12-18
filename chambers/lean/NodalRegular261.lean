import CompactChord261

/-! Regular infinity and a simple nonfocal affine zero set suffice
for membership in the complement of the closed cycle discriminant.
This includes repeated eigenvalues and all three leading degrees. -/
open Set Filter
open scoped Topology
namespace Chambers
variable {f : Coeff}

theorem Collar.Clear.acyclic (h : Collar.Clear f) (hi : ¬badInfinity f) : ¬ circuit f := by
  by_cases hl : leadingTag f = 2
  · intro he
    obtain ⟨N⟩ := network_of_circuit he
    obtain ⟨g,G,hG⟩ := N.screen h ((infinity_regular_iff _).mp hi).1 hl
    exact hG.impossible
  exact h.no_circuit hi hl

theorem Collar.Clear.near (h : Collar.Clear f) (hi : ¬badInfinity f) :
    ∀ᶠ g in 𝓝 f, (¬ badFinite g) ∧ (¬ badInfinity g) ∧
      (∀ z T, ¬ ClosedOrbit g z T) ∧ (¬ circuit g) := by
  obtain ⟨hr,hd⟩ := (infinity_regular_iff f).mp hi
  filter_upwards [h.persists hr,open_leading_poly.eventually_mem hr,
    continuous_delta.continuousAt.eventually_ne hd] with g h₁ h₂ h₃
  have hi := infinity_regular h₂ h₃
  exact ⟨h₁.hyper,hi,fun _ _ => h₁.no_orbit,h₁.acyclic hi⟩

theorem Collar.Clear.mem (h : Collar.Clear f) (hi : ¬badInfinity f) : f ∈ U := by
  apply mem_of_eventually
  filter_upwards [h.near hi] with g hg
  rintro (hf|hf|⟨z,T,hz,_⟩|hc)
  · exact hg.1 hf
  · exact hg.2.1 hf
  · exact hg.2.2.1 z T hz
  exact hg.2.2.2 hc

theorem Nonfocal.regular (hn : Nonfocal f) (hi : ¬badInfinity f) (hs : SimpleZeros f) : f ∈ U :=
  (hn.clear hi hs).mem hi

theorem Nonfocal.near (hn : Nonfocal f) (hi : ¬badInfinity f) (hs : SimpleZeros f) :
    ∀ᶠ g in 𝓝 f, (¬ badFinite g) ∧ (¬ badInfinity g) ∧
      (∀ z T, ¬ ClosedOrbit g z T) ∧ (¬ circuit g) :=
  (hn.clear hi hs).near hi

theorem Nonfocal.criterion (hn : Nonfocal f) :
    f ∈ U ↔ (¬ badInfinity f) ∧ SimpleZeros f :=
  ⟨fun h => ⟨fun he => no_event h (.inr (.inl he)),simple_of_mem h⟩,
    fun h => hn.regular h.1 h.2⟩

end Chambers