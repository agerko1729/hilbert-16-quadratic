import Sum225261
import TripleFirst261
import TripleSecond261
import TripleThird261

/-! The six oscillator certificates distinguish six components
of the three-orbit layer through their equilibrium profiles. -/
open Function
noncomputable section
namespace Chambers
open Chambers.Affine

namespace Pairs
def tripleLabels : Fin 6 → Profile :=
  ![(3,0,1,1),(3,1,1,0),(3,0,2,0),(3,2,1,1),(3,1,2,1),(3,3,1,0)]

theorem triple_rows (i : Fin 6) : ∃ y : sourceFields (-1) equalCounts,
    Hopf.row y = (tripleLabels i,3,3) := by
  fin_cases i
  · exact triple02.realizes (by norm_num)
  · exact triple03.realizes (by norm_num)
  · exact triple04.realizes (by norm_num)
  · exact triple05.realizes (by norm_num)
  · exact triple06.realizes (by norm_num)
  · exact triple07.realizes (by norm_num)

theorem six_triples : 6 ≤ bins (-1) equalCounts (3,3) := by
  apply layer_lower (fun y => (Hopf.row y).1) (fun _ _ he => congrArg Prod.fst (Hopf.row_eq he))
    6 tripleLabels (by decide)
  intro i
  obtain ⟨y,hy⟩ := triple_rows i
  exact ⟨y,congrArg Prod.fst hy,congrArg Prod.snd hy⟩
end Pairs

theorem minus_thirty_four : 34 ≤ countOne (-1) := by
  calc
    (34 : Cardinal.{0}) = 14+14+6 := by norm_num
    _ ≤ bins (-1) equalCounts (1,1) + bins (-1) equalCounts (2,2) + bins (-1) equalCounts (3,3) :=
      add_le_add (add_le_add OneOrbit.three Pairs.Three.bound) Pairs.six_triples
    _ ≤ _ := bins_three (by norm_num) (by norm_num) (by norm_num)

theorem lower249 : 249 ≤ B2 := by
  rw [count_decomposition]
  calc
    (249:Cardinal.{0}) = 39 + 4*(13+34) + 2*(7+4) := by norm_num
    _ ≤ _ := by
      gcongr
      · exact Chart.empty_lower
      · exact plus_thirteen
      · exact minus_thirty_four
      · exact Dual.seven_plus
      · exact Dual.four_minus

end Chambers
