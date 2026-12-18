import CrowdLayers261

/-! Every two-nest chamber has one of five size pairs. In the
one-direction family the bounds on these five layers match the
lower count given by regular witnesses. -/
open Set
noncomputable section
namespace Chambers.Dual
open Chambers.Affine

theorem bound_five (s : ℝ) :
    countTwo s ≤ bins s unequalCounts (2,1) + bins s unequalCounts (3,2) +
      bins s unequalCounts (3,1) + bins s unequalCounts (4,3) + bins s unequalCounts (4,1) := by
  let T := layer s unequalCounts
  have hc : T (2,1) ∪ T (3,2) ∪ T (3,1) ∪ T (4,3) ∪ T (4,1)=univ := by
    apply eq_univ_of_forall
    intro c
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe c
    have hh (n) (h : sizes x 0=n) : ConnectedComponents.mk x∈T n := ⟨x,rfl,h⟩
    rcases possibilities x with h|h|h|h|h
    · exact .inl (.inl (.inl (.inl (hh _ h))))
    · exact .inl (.inl (.inl (.inr (hh _ h))))
    · exact .inl (.inl (.inr (hh _ h)))
    · exact .inl (.inr (hh _ h))
    exact .inr (hh _ h)
  rw [countTwo,←Cardinal.mk_univ,←hc]
  apply (Cardinal.mk_union_le _ _).trans
  apply add_le_add_left
  apply (Cardinal.mk_union_le _ _).trans
  apply add_le_add_left
  apply (Cardinal.mk_union_le _ _).trans
  apply add_le_add_left
  exact Cardinal.mk_union_le _ _

theorem exact_nine : countTwo 1=9 := by
  refine le_antisymm ((bound_five 1).trans ?_) nine_plus
  rw [plus_single,Ascend.plus_large,Ascend.plus_small]
  calc
    _ ≤ (5:Cardinal)+1+1+1+1 := by
      gcongr
      · exact plus_double (.inl rfl)
      exact plus_double (.inr rfl)
    _ = 9 := by norm_num
end Chambers.Dual
