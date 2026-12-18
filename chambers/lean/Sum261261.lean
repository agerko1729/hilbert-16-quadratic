import Sum249261
import OuterFull261

/-! The unconditional lower bound for the number of connected components
of the full twelve-dimensional coefficient locus. -/
open Set Function
noncomputable section
namespace Chambers
open Chambers.Affine
namespace Dual
set_option maxHeartbeats 1700000

theorem nine_plus : 9 ≤ countTwo 1 := by
  obtain ⟨y,z,hy,hz⟩ := ShiGeometry.realize
  obtain ⟨u,v,hu,hv⟩ := Opposite.plus_both
  let r : Fin 8 → Profile × ℕ∞ × ℕ∞ :=
    ![((1,0,1,1),2,1),((1,1,1,2),2,1),((1,1,2,1),2,1),((1,2,1,1),2,1),
      (profile y,4,3),(profile z,4,1),(profile u,3,2),(profile v,3,1)]
  have hi : Injective r := by
    intro i j he
    fin_cases i <;> fin_cases j <;> first | rfl | exfalso; norm_num [r] at he
  apply add_ninth r hi
  intro i
  fin_cases i
  · obtain ⟨x,hx⟩ := row1.gives (s:=1) (by norm_num [sign])
    exact ⟨x,hx,by norm_num [r,repeated]⟩
  · obtain ⟨x,hx⟩ := row2.gives (s:=1) (by norm_num [sign])
    exact ⟨x,hx,by norm_num [r,repeated]⟩
  · obtain ⟨x,hx⟩ := row3.gives (s:=1) (by norm_num [sign])
    exact ⟨x,hx,by norm_num [r,repeated]⟩
  · obtain ⟨x,hx,hs⟩ := row4.witness (s:=1) (by norm_num [sign])
    exact ⟨x,hx,fun _ => hs.not.mpr (by norm_num)⟩
  · have he := congrArg Prod.snd hy
    exact ⟨y,Prod.ext rfl he,by norm_num [r,repeated]⟩
  · have he := congrArg Prod.snd hz
    exact ⟨z,Prod.ext rfl he,by norm_num [r,repeated]⟩
  · exact ⟨u,Prod.ext rfl hu,by norm_num [r,repeated]⟩
  · exact ⟨v,Prod.ext rfl hv,by norm_num [r,repeated]⟩

theorem eight_minus : 8 ≤ countTwo (-1) := by
  obtain ⟨y,z,hy,hz⟩ := Opposite.large_both
  obtain ⟨u,v,hu,hv⟩ := Opposite.minus_both
  let r : Fin 8 → Profile × ℕ∞ × ℕ∞ :=
    ![((3,0,1,1),2,1),((3,1,1,2),2,1),((3,1,2,1),2,1),((3,2,1,1),2,1),
      (profile y,4,3),(profile z,4,1),(profile u,3,2),(profile v,3,1)]
  have hi : Injective r := by
    intro i j he
    fin_cases i <;> fin_cases j <;> first | rfl | exfalso; norm_num [r] at he
  apply Hopf.rows_lower 8 r hi
  intro i
  fin_cases i
  · exact row5.gives (by norm_num [sign])
  · exact row6.gives (by norm_num [sign])
  · exact row7.gives (by norm_num [sign])
  · exact row8.gives (by norm_num [sign])
  · exact ⟨y,Prod.ext rfl hy⟩
  · exact ⟨z,Prod.ext rfl hz⟩
  · exact ⟨u,Prod.ext rfl hu⟩
  · exact ⟨v,Prod.ext rfl hv⟩

end Dual

/-- There are at least 261 connected components in the regular locus. -/
theorem lower261 : 261 ≤ B2 := by
  rw [count_decomposition]
  calc
    (261:Cardinal.{0}) = 39 + 4*(13+34) + 2*(9+8) := by norm_num
    _ ≤ _ := by
      gcongr
      · exact Chart.empty_lower
      · exact plus_thirteen
      · exact minus_thirty_four
      · exact Dual.nine_plus
      · exact Dual.eight_minus

end Chambers

