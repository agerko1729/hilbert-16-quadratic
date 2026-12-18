import AscendPullEscape261

/-! Every chamber with four periodic orbits reaches
a cleared Bautin unfolding. Both marked layer counts
are exact for each angular type. -/
open Set
noncomputable section
namespace Chambers.Ascend
open Chambers.Affine

theorem four_reaches : Reaches 4 := by
  intro x m hz ha hn
  by_contra hf
  obtain ⟨p,hp,_,_,_,h⟩ := four_cubic hz ha hn hf
  let E := min (3*p.C) p.e
  obtain ⟨l,hd,⟨u⟩,⟨s⟩,ht,_⟩ := h E (min_le_left _ _) (min_le_right _ _)
  exact WideLast.escape s hp hd (min_le_left _ _) u ht

theorem minus_large : bins (-1) unequalCounts (4,3)=1 := (minus_four four_reaches).1
theorem minus_small : bins (-1) unequalCounts (4,1)=1 := (minus_four four_reaches).2

end Chambers.Ascend