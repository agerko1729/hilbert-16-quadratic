import DualSign261

/-! Nine distinct normalized configurations with two one-cycle
nests, and two further normalized configurations with four cycles. -/
open Set Function
noncomputable section
namespace Chambers.Dual
open Chambers.Affine
variable {s : ℝ}

theorem row_eq {x y : Fields s} (h : ConnectedComponents.mk x = ConnectedComponents.mk y) :
    Hopf.row x = Hopf.row y := by
  let g : Fields s → U := fun z => ⟨z.val,z.2.1⟩
  have hg : Continuous g := continuous_subtype_val.subtype_mk _
  have ht := signature_constant.apply_eq_of_isPreconnected isPreconnected_connectedComponent
    (ConnectedComponents.coe_eq_coe'.mp h) mem_connectedComponent
  have hm := congrArg hg.connectedComponentsMap h
  rw [Continuous.connectedComponentsMap_mk,Continuous.connectedComponentsMap_mk] at hm
  have he : profile x.val = profile y.val := profile_eq (a:=g x) (b:=g y) hm
  have he' := congrArg Prod.snd ht
  exact Prod.ext he he'

def repeated : Profile × ℕ∞ × ℕ∞ := ((1,2,1,1),2,1)

theorem add_ninth {n : ℕ} (r : Fin n → Profile × ℕ∞ × ℕ∞) (hr : Injective r)
    (hw : ∀ i, ∃ y : Fields 1, Hopf.row y = r i ∧ (r i = repeated → ¬0 < test y)) :
    (↑(n+1):Cardinal) ≤ countTwo 1 := by
  choose y hy hd using hw
  obtain ⟨z,hz,he⟩ := row9.witness (s:=1) (by norm_num [sign])
  have hp : 0 < test z := he.2 (by norm_num)
  have hne (i) (h : ConnectedComponents.mk (y i) = ConnectedComponents.mk z) : False :=
    hd i ((hy i).symm.trans ((row_eq h).trans hz)) ((invariant h).mpr hp)
  let u : Option (Fin n) → Fields 1 := fun k => Option.elim k z y
  have hi : Injective (fun i => ConnectedComponents.mk (u i)) := by
    rintro (_|i) (_|j) h
    · rfl
    · exact (hne j h.symm).elim
    · exact (hne i h).elim
    congr 1
    exact hr ((hy i).symm.trans ((row_eq h).trans (hy j)))
  simpa only [countTwo,CenteredComponents,Fields,Cardinal.mk_option,Cardinal.mk_fin,Nat.cast_add,Nat.cast_one] using Cardinal.mk_le_of_injective hi

theorem seven_plus : 7 ≤ countTwo 1 := by
  obtain ⟨y,z,hy,hz⟩ := ShiGeometry.realize
  let r : Fin 6 → Profile × ℕ∞ × ℕ∞ :=
    ![((1,0,1,1),2,1),((1,1,1,2),2,1),((1,1,2,1),2,1),((1,2,1,1),2,1),
      (profile y,4,3),(profile z,4,1)]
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

theorem twenty_two : countEmpty + 4*(countOne 1+countOne (-1))+22 ≤ B2 := by
  rw [count_decomposition]
  have h : (22:Cardinal) ≤ 2*(countTwo 1 + countTwo (-1)) := by
    calc
      (22:Cardinal) = 2*(7+4) := by norm_num
      _ ≤ _ := by gcongr; exacts [seven_plus,four_minus]
  gcongr

end Chambers.Dual
