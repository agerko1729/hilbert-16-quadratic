import AscendWitness261
import Sum249261

/-! Exact count of the components attached in the saturated
clockwise source sector to cleared third-order weak marks, and
of the components of the marked cleared locus itself. -/
open Set Function
noncomputable section
namespace Chambers.Bautin

def Stamp : Fin 6 ⊕ Bool → U → Prop
  | .inl i, x => (field x).cycles.encard=3 ∧ profile x=Pairs.tripleLabels i
  | .inr i, x => (field x).cycles.encard=4 ∧ angularTag x=(if i then 3 else 1)

theorem stamps (i : Fin 6 ⊕ Bool) : ∃ x : U, ConnectedComponents.mk x∈attached ∧ Stamp i x := by
  rcases i with i|(_|_)
  · fin_cases i
    · exact Pairs.order02.attain
    · exact Pairs.order03.attain
    · exact Pairs.order04.attain
    · exact Pairs.order05.attain
    · exact Pairs.order06.attain
    · exact Pairs.order07.attain
  · exact ShiGeometry.attain
  exact Opposite.attain

theorem same_count {x y : U} (h : ConnectedComponents.mk x=ConnectedComponents.mk y) :
    (field x).cycles.encard=(field y).cycles.encard := by
  have ht := Capture.count_constant.apply_eq_of_isPreconnected isPreconnected_connectedComponent
    (ConnectedComponents.coe_eq_coe'.mp h) mem_connectedComponent
  simpa only [sphere_count_eq (nonneutral x.2),sphere_count_eq (nonneutral y.2)] using ht

theorem stamp_inj {x y : U} {i j : Fin 6 ⊕ Bool} (hx : Stamp i x) (hy : Stamp j y)
    (h : ConnectedComponents.mk x=ConnectedComponents.mk y) : i=j := by
  have hc := same_count h
  rcases i with i|i <;> rcases j with j|j
  · have hi : Injective Pairs.tripleLabels := by decide
    exact congrArg Sum.inl (hi (hx.2.symm.trans ((profile_eq h).trans hy.2)))
  · rw [hx.1,hy.1] at hc
    norm_num at hc
  · rw [hx.1,hy.1] at hc
    norm_num at hc
  have hh := hx.2.symm.trans ((tags_eq h).1.trans hy.2)
  cases i <;> cases j <;> simp_all

theorem eight_attached : Cardinal.mk attached=8 := by
  choose x hx hi using stamps
  let g : Fin 6 ⊕ Bool → attached := fun i => ⟨ConnectedComponents.mk (x i),hx i⟩
  have hg : Injective g := fun i j he => stamp_inj (hi i) (hi j) (congrArg Subtype.val he)
  apply le_antisymm at_most_eight
  calc
    _ = Cardinal.mk (Fin 6 ⊕ Bool) := by rw [Cardinal.mk_fintype];norm_num
    _ ≤ _ := Cardinal.mk_le_of_injective hg

theorem eight_cleared : Cardinal.mk (ConnectedComponents Cleared)=8 :=
  le_antisymm cleared_upper (eight_attached ▸ cleared_lower)

end Chambers.Bautin
