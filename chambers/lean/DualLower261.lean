import DualWitness261
import ShiLower261

/-! The lower estimate from dual profiles and the four-cycle split.
No distinction is required here between the two four-equilibrium
dual examples of angular class one with two saddles. -/
open Set Function
noncomputable section
namespace Chambers.Dual
open Chambers.Affine
variable {a b c : ℝ} {q : Profile} {s : ℝ}

theorem Test.gives (h : Test a b c q) (he : Dual.sign q = s) :
    ∃ y : sourceFields s unequalCounts, Hopf.row y = (q,2,1) := by
  subst s
  exact h.realizes

theorem four_minus : 4 ≤ countTwo (-1) := by
  let r : Fin 4 → Profile × ℕ∞ × ℕ∞ :=
    ![((3,0,1,1),2,1),((3,1,1,2),2,1),((3,1,2,1),2,1),((3,2,1,1),2,1)]
  have hi : Injective r := by
    intro i j he
    have h := congrArg Prod.fst he
    fin_cases i <;> fin_cases j <;> first | rfl | exfalso; norm_num [r] at h
  apply Hopf.rows_lower 4 r hi
  intro i
  fin_cases i
  · exact row5.gives (by norm_num [sign])
  · exact row6.gives (by norm_num [sign])
  · exact row7.gives (by norm_num [sign])
  · exact row8.gives (by norm_num [sign])

theorem six_plus : 6 ≤ countTwo 1 := by
  obtain ⟨y,z,hy,hz⟩ := ShiGeometry.realize
  let r : Fin 6 → Profile × ℕ∞ × ℕ∞ :=
    ![((1,0,1,1),2,1),((1,1,1,2),2,1),((1,1,2,1),2,1),((1,2,1,1),2,1),
      (profile y,4,3),(profile z,4,1)]
  have hi : Injective r := by
    intro i j he
    fin_cases i <;> fin_cases j <;> first | rfl | exfalso; norm_num [r] at he
  apply Hopf.rows_lower 6 r hi
  intro i
  fin_cases i
  · exact row1.gives (by norm_num [sign])
  · exact row2.gives (by norm_num [sign])
  · exact row3.gives (by norm_num [sign])
  · exact row4.gives (by norm_num [sign])
  · have he := congrArg Prod.snd hy
    exact ⟨y,Prod.ext rfl he⟩
  · have he := congrArg Prod.snd hz
    exact ⟨z,Prod.ext rfl he⟩

theorem twenty : countEmpty + 4*(countOne 1+countOne (-1))+20 ≤ B2 := by
  rw [count_decomposition]
  have h : (20:Cardinal) ≤ 2*(countTwo 1 + countTwo (-1)) := by
    calc
      (20:Cardinal) = 2*(6+4) := by norm_num
      _ ≤ _ := by gcongr; exacts [six_plus,four_minus]
  gcongr

end Chambers.Dual
