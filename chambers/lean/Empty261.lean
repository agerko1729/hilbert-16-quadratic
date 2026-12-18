import NoAffine261
import Align261

/-! Exhaustion of the two chambers with no affine equilibrium.
Paths take place in the full coefficient space. -/
open Set
noncomputable section
namespace Chambers

theorem NoAffine.normalize {f : Coeff} (h : NoAffine f) (hf : f ∈ U) :
    JoinedIn U f (DirectedPath.normal (angularTag f)) := by
  obtain ⟨a,b,hp⟩ := h.direct (regular_of_mem hf)
  obtain ⟨g,hg,he⟩ := align_direct hp hf
  rw [path_angular he]
  exact he.trans (DirectedPath.normalize hg he.target_mem)

theorem NoAffine.classify {f g : ↥U} (hf : NoAffine f) (hg : NoAffine g) :
    ConnectedComponents.mk f = ConnectedComponents.mk g ↔ angularTag f = angularTag g := by
  constructor
  · intro h; exact (tags_eq h).1
  · intro h
    have ha := hf.normalize f.property
    have hb := hg.normalize g.property
    rw [h] at ha
    exact path_component (ha.trans hb.symm)

def noAffineComponents : Set (ConnectedComponents U) :=
  {c | ∃ x : ↥U, NoAffine x ∧ ConnectedComponents.mk x = c}

theorem noAffine_components_eq : noAffineComponents =
    {ConnectedComponents.mk DirectedPath.one, ConnectedComponents.mk DirectedPath.three} := by
  ext c
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨f,hf,rfl⟩
    have he := hf.normalize f.property
    by_cases h : angularTag f = 3
    · rw [DirectedPath.normal,ite_eq_left h] at he
      exact Or.inr (path_component he)
    · rw [DirectedPath.normal,ite_eq_right h] at he
      exact Or.inl (path_component he)
  · intro h
    rcases h with rfl|rfl
    · exact ⟨DirectedPath.one,
        (DirectedPath.adjust_direct DirectedPath.fixed_direct 0 1 0).no_zero,rfl⟩
    · exact ⟨DirectedPath.three,
        (DirectedPath.adjust_direct DirectedPath.fixed_direct 0 (-1) 0).no_zero,rfl⟩

theorem exactly_two_without_zeros : noAffineComponents.encard = 2 := by
  rw [noAffine_components_eq, Set.encard_pair DirectedPath.distinct]

end Chambers
