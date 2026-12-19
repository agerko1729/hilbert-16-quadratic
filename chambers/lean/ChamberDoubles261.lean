import ExactTwoBounds261

open Set Function
noncomputable section
namespace Chambers
open Chambers.Affine
namespace ByCount
theorem one_bin {s:ℝ} {k:ℕ∞×ℕ∞} (x:sourceFields s unequalCounts) (h:sizes x 0=k):
    1≤bins s unequalCounts k:=
  Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr
    (show Nonempty (layer s unequalCounts k) from ⟨⟨ConnectedComponents.mk x,x,rfl,h⟩⟩))
theorem plus_dual_three:bins 1 unequalCounts (3,1)=1 ∧ bins 1 unequalCounts (3,2)=1:=by
  obtain ⟨x,y,hx,hy⟩:=Opposite.plus_both
  exact ⟨le_antisymm (Dual.plus_double (.inr rfl)) (one_bin y hy),
    le_antisymm (Dual.plus_double (.inl rfl)) (one_bin x hx)⟩
theorem minus_dual_three:bins (-1) unequalCounts (3,1)=1 ∧ bins (-1) unequalCounts (3,2)=1:=by
  obtain ⟨x,y,hx,hy⟩:=Opposite.minus_both
  exact ⟨le_antisymm Ascend.Duets.three_dual_upper.2 (one_bin y hy),
    le_antisymm Ascend.Duets.three_dual_upper.1 (one_bin x hx)⟩
end ByCount

end Chambers
