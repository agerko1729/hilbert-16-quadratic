import ExtremeSamples261
import RationalLower261

/-! Additional distinctions from the configurations of the other nodes. -/
open Set Function
noncomputable section
namespace Chambers.Extreme.Witness
open Chambers.Affine

def profiles : Fin 9 → Profile :=
  ![(3,0,2,0),(3,1,1,0),(3,1,2,1),(3,2,1,1),(3,2,2,0),(3,3,1,0),
    (3,0,1,1),(3,1,3,0),(3,1,1,2)]

theorem realized (i : Fin 9) :
    ∃ y : sourceFields (-1) equalCounts, Hopf.row y = (profiles i,1,1) := by
  fin_cases i
  · exact Double.Witness.row6.both.1
  · exact Double.Witness.row7.both.1
  · exact row2.both.1
  · exact Double.Witness.row9.both.1
  · exact Double.Witness.row10.both.1
  · exact Double.Witness.row11.both.1
  · exact row1.both.1
  · exact row3.both.1
  · exact row4.both.1

theorem nine : 9 ≤ countOne (-1) := by
  have hi : Injective profiles := by unfold Injective profiles; decide +kernel
  have hh : Injective (fun i => (profiles i,(1:ℕ∞),(1:ℕ∞))) :=
    fun i j h => hi (congrArg Prod.fst h)
  exact Hopf.rows_lower 9 _ hh realized

def emptyProfiles : Fin 25 → Profile := ![
  (1,0,0,0),(3,0,0,0),(3,2,0,0),(1,1,0,1),(1,1,1,0),(3,1,0,1),(3,1,1,0),(3,3,0,1),(3,3,1,0),(1,0,1,1),(3,0,1,1),(1,2,1,1),(3,2,1,1),(3,1,1,2),(3,1,2,1),
  (1,1,1,2),(1,1,2,1),(1,2,0,2),(1,2,2,0),(3,2,0,2),(3,2,2,0),(3,0,0,2),(3,0,2,0),(3,1,0,3),(3,1,3,0)]

set_option maxRecDepth 7600 in
theorem emptyProfiles_injective : Injective emptyProfiles := by
  unfold Injective emptyProfiles
  decide +kernel

theorem realized_empty (i : Fin 25) : Double.vacant (emptyProfiles i) := by
  fin_cases i
  · exact Double.Witness.realized_empty 0
  · exact Double.Witness.realized_empty 1
  · exact Double.Witness.realized_empty 2
  · exact Double.Witness.realized_empty 3
  · exact Double.Witness.realized_empty 4
  · exact Double.Witness.realized_empty 5
  · exact Double.Witness.realized_empty 6
  · exact Double.Witness.realized_empty 7
  · exact Double.Witness.realized_empty 8
  · exact Double.Witness.realized_empty 9
  · exact Double.Witness.realized_empty 10
  · exact Double.Witness.realized_empty 11
  · exact Double.Witness.realized_empty 12
  · exact Double.Witness.realized_empty 13
  · exact Double.Witness.realized_empty 14
  · exact Double.Witness.realized_empty 15
  · exact Double.Witness.realized_empty 16
  · exact Double.Witness.realized_empty 17
  · exact Double.Witness.realized_empty 18
  · exact Double.Witness.realized_empty 19
  · exact Double.Witness.realized_empty 20
  · exact row1.both.2
  · exact row1.both.2.reverse
  · exact row4.both.2
  · exact row4.both.2.reverse

theorem empty_lower : 25 ≤ countEmpty :=
  empty_profile_lower 25 emptyProfiles emptyProfiles_injective realized_empty

theorem lower : 89 ≤ B2 := by
  rw [count_decomposition]
  calc
    (89:Cardinal.{0}) = 25 + 4*(6+9) + 2*(2+0) := by norm_num
    _ ≤ _ := by
      gcongr
      · exact empty_lower
      · exact Double.Witness.lower0
      · exact nine
      · exact ShiGeometry.two
      · exact bot_le

end Chambers.Extreme.Witness
