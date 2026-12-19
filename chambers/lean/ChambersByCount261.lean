import ChamberBlocks261
import ChamberWeights261
import ChamberDoubles261
import Exact261
import CrowdNormalizedSix261

open Set Function
noncomputable section
namespace Chambers
open Chambers.Affine

/-- Counts indexed by periodic orbit number, including zero for every
number outside the range zero through four. -/
def distribution (n:ℕ∞):Cardinal.{0}:=
  if n=0 then 39 else if n=1 then 84 else if n=2 then 98
  else if n=3 then 32 else if n=4 then 8 else 0

namespace ByCount
theorem at_zero:Cardinal.mk (countComponents 0)=39:=by
  have h (s:ℝ):block s equalCounts 0=0:=no_single s (by norm_num) (by norm_num) (by norm_num)
  have k (s:ℝ):block s unequalCounts 0=0:=no_dual s (by norm_num) (by norm_num) (by norm_num)
  rw [weighted,empty,countEmpty_exact,h,h,k,k]
  norm_num
theorem at_one:Cardinal.mk (countComponents 1)=84:=by
  have he:=le_antisymm (exact_iff_pairs.mp exact261).1 OneOrbit.three
  have k (s:ℝ):block s unequalCounts 1=0:=no_dual s (by norm_num) (by norm_num) (by norm_num)
  rw [weighted,occupied (by norm_num),single,single,OneOrbit.Plus.exact_seven,he,k,k]
  norm_num
theorem at_two:Cardinal.mk (countComponents 2)=98:=by
  have he:=le_antisymm (exact_iff_pairs.mp exact261).2 Pairs.Three.bound
  rw [weighted,occupied (by norm_num),single,single,Pairs.One.exact_six,he,dual₂,dual₂,Dual.plus_single,Dual.minus_single]
  norm_num
theorem at_three:Cardinal.mk (countComponents 3)=32:=by
  rw [weighted,occupied (by norm_num),single,single,Ascend.no_triple,three_nested,dual₃,dual₃,
    plus_dual_three.1,plus_dual_three.2,minus_dual_three.1,minus_dual_three.2]
  norm_num
theorem at_four:Cardinal.mk (countComponents 4)=8:=by
  have k (s:ℝ):block s equalCounts 4=0:=no_single s (by norm_num) (by norm_num) (by norm_num)
  rw [weighted,occupied (by norm_num),k,k,dual₄,dual₄,Ascend.plus_large,Ascend.plus_small,Ascend.minus_large,Ascend.minus_small]
  norm_num
theorem otherwise {n:ℕ∞} (ha:n≠0) (hb:n≠1) (hc:n≠2) (hd:n≠3) (he:n≠4):
    Cardinal.mk (countComponents n)=0:=by
  rw [weighted,occupied ha,no_single _ hb hc hd,no_single _ hb hc hd,no_dual _ hc hd he,no_dual _ hc hd he]
  norm_num
end ByCount

/-- Distribution of the ambient connected components by periodic orbit count. -/
theorem components_by_count (n:ℕ∞):Cardinal.mk (countComponents n)=distribution n:=by
  unfold distribution
  split_ifs with ha hb hc hd he
  · subst n;exact ByCount.at_zero
  · subst n;exact ByCount.at_one
  · subst n;exact ByCount.at_two
  · subst n;exact ByCount.at_three
  · subst n;exact ByCount.at_four
  exact ByCount.otherwise ha hb hc hd he

/-- Distribution of connected components of the actual level sets in
coefficient space. -/
theorem level_components_by_count (n:ℕ∞):
    Cardinal.mk (ConnectedComponents (countLevel n))=distribution n:=
  (Cardinal.mk_congr (levelEquiv n)).trans (components_by_count n)

end Chambers
