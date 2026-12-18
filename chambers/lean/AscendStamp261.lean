import AscendEight261
import AscendOther261

/-! All eight attached ambient components are distinguished by
orbit count, angular count and the finite profile. -/
open Set Function
noncomputable section
namespace Chambers.Bautin

def stamped (i : Fin 6 ⊕ Bool) : U := (stamps i).choose
theorem stamped_spec (i : Fin 6 ⊕ Bool) :
    ConnectedComponents.mk (stamped i)∈attached ∧ Stamp i (stamped i) := (stamps i).choose_spec

def nameOf (i : Fin 6 ⊕ Bool) : attached := ⟨ConnectedComponents.mk (stamped i),(stamped_spec i).1⟩

theorem stamp_complete : Bijective nameOf := by
  have hs : Injective nameOf := fun i j he => stamp_inj (stamped_spec i).2 (stamped_spec j).2
    (congrArg Subtype.val he)
  refine ⟨hs,?_⟩
  intro c
  by_contra! hc
  let f : Option (Fin 6 ⊕ Bool) → attached := fun i => Option.elim i c nameOf
  have h : Injective f := by
    rintro (_|x) (_|y) he
    · rfl
    · exact (hc y he.symm).elim
    · exact (hc x he).elim
    exact congrArg some (hs he)
  have hh := (Cardinal.mk_le_of_injective h).trans at_most_eight
  rw [Cardinal.mk_fintype] at hh
  norm_num at hh

theorem attached_triple {x : U} (h : ConnectedComponents.mk x∈attached)
    (hx : (field x).cycles.encard=3) :
    ∃ i : Fin 6, ConnectedComponents.mk x=(nameOf (.inl i)).val := by
  obtain ⟨i,he⟩ := stamp_complete.2 ⟨ConnectedComponents.mk x,h⟩
  have hh := congrArg Subtype.val he
  rcases i with i|i
  · exact ⟨i,hh.symm⟩
  have hc := same_count hh
  rw [hx,(stamped_spec (.inr i)).2.1] at hc
  norm_num at hc

theorem attached_four {x : U} (h : ConnectedComponents.mk x∈attached)
    (hx : (field x).cycles.encard=4) (h₃ : angularTag x.val=3) :
    ConnectedComponents.mk x=(nameOf (.inr true)).val := by
  obtain ⟨i,he⟩ := stamp_complete.2 ⟨ConnectedComponents.mk x,h⟩
  have hh := congrArg Subtype.val he
  have hk : i=Sum.inr true := stamp_inj (stamped_spec i).2 ⟨hx,h₃⟩ hh
  rw [hk] at hh
  exact hh.symm

end Chambers.Bautin
