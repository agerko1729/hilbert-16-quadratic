import Birth261
import ShiLower261

/-! Distinct profiles among explicitly realized simple Hopf chambers.
The count includes both signs of time and either direction of rotation. -/
open Set Function
noncomputable section
namespace Chambers.Double.Witness
open Chambers.Affine
def profiles0 : Fin 6 → Profile := ![(1,0,2,0),(1,1,1,0),(1,1,2,1),(1,1,3,0),(1,2,1,1),(1,2,2,0)]

theorem lower0 : 6 ≤ countOne 1 := by
  have hi : Injective profiles0 := by unfold Injective profiles0; decide +kernel
  have hh : Injective (fun i => (profiles0 i,(1:ℕ∞),(1:ℕ∞))) :=
    fun i j h => hi (congrArg Prod.fst h)
  apply Hopf.rows_lower 6 _ hh
  intro i
  fin_cases i
  · exact row0.both.1
  · exact row1.both.1
  · exact row2.both.1
  · exact row3.both.1
  · exact row4.both.1
  · exact row5.both.1

def profiles1 : Fin 6 → Profile := ![(3,0,2,0),(3,1,1,0),(3,1,2,1),(3,2,1,1),(3,2,2,0),(3,3,1,0)]

theorem lower1 : 6 ≤ countOne (-1) := by
  have hi : Injective profiles1 := by unfold Injective profiles1; decide +kernel
  have hh : Injective (fun i => (profiles1 i,(1:ℕ∞),(1:ℕ∞))) :=
    fun i j h => hi (congrArg Prod.fst h)
  apply Hopf.rows_lower 6 _ hh
  intro i
  fin_cases i
  · exact row6.both.1
  · exact row7.both.1
  · exact row8.both.1
  · exact row9.both.1
  · exact row10.both.1
  · exact row11.both.1

def emptyProfiles : Fin 21 → Profile := ![
  (1,0,0,0),(3,0,0,0),(3,2,0,0),(1,1,0,1),(1,1,1,0),(3,1,0,1),(3,1,1,0),(3,3,0,1),(3,3,1,0),(1,0,1,1),(3,0,1,1),(1,2,1,1),(3,2,1,1),(3,1,1,2),(3,1,2,1),
  (1,1,1,2),(1,1,2,1),(1,2,0,2),(1,2,2,0),(3,2,0,2),(3,2,2,0)]

set_option maxRecDepth 6000 in
theorem emptyProfiles_injective : Injective emptyProfiles := by
  unfold Injective emptyProfiles
  decide +kernel

open Potential in
theorem realized_empty (i : Fin 21) : vacant (emptyProfiles i) := by
  have row {a h k e : ℝ} {q : Profile}
      (cert : ¬badFinite (axial a h k e) ∧ ¬badInfinity (axial a h k e) ∧
        profile (axial a h k e) = q) : vacant q :=
    ⟨axial a h k e,gradient_empty cert.1 cert.2.1 (continuous_value _ _ _ _ _ _ _).continuousOn
      (gradient _ _ _ _ _ _ _),cert.2.2⟩
  fin_cases i
  · exact row sample0010
  · exact row sample0030
  · exact row sample0230
  · exact row sample1110
  · exact row sample1111
  · exact row sample1130
  · exact row sample1131
  · exact row sample1330
  · exact row sample1331
  · exact row sample2011
  · exact row sample2031
  · exact row sample2211
  · exact row sample2231
  · exact row sample3131
  · exact row sample3132
  · exact row2.both.2
  · exact row2.both.2.reverse
  · exact row4.both.2
  · exact row4.both.2.reverse
  · exact row9.both.2
  · exact row9.both.2.reverse

theorem empty_lower : 21 ≤ countEmpty :=
  empty_profile_lower 21 emptyProfiles emptyProfiles_injective realized_empty

theorem lower : 73 ≤ B2 := by
  rw [count_decomposition]
  calc
    (73:Cardinal.{0}) = 21 + 4*(6+6) + 2*(2+0) := by norm_num
    _ ≤ _ := by
      gcongr
      · exact empty_lower
      · exact lower0
      · exact lower1
      · exact ShiGeometry.two
      · exact bot_le

end Chambers.Double.Witness
