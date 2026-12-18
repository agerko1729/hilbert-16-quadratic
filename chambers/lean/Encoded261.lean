import WeakRows261

/-! Counting any finite list of realizable and separated labels
in a centered family. -/
open Function Set
noncomputable section
namespace Chambers.Hopf
open Chambers.Affine
variable {s : ℝ} {Q : ℕ∞ × ℕ∞ → Prop}

theorem row_eq {x y : sourceFields s Q} (h : ConnectedComponents.mk x = ConnectedComponents.mk y) :
    row x = row y := by
  let g : sourceFields s Q → U := fun x => ⟨x.val,x.2.1⟩
  have hg : Continuous g := continuous_subtype_val.subtype_mk _
  have ht := signature_constant.apply_eq_of_isPreconnected isPreconnected_connectedComponent
    (ConnectedComponents.coe_eq_coe'.mp h) mem_connectedComponent
  have hm := congrArg hg.connectedComponentsMap h
  rw [Continuous.connectedComponentsMap_mk,Continuous.connectedComponentsMap_mk] at hm
  have he := profile_eq (a:=g x) (b:=g y) hm
  have hs := congrArg Prod.snd ht
  exact Prod.ext he hs

theorem encoded_lower {A : Type} (code : sourceFields s Q → A)
    (sep : ∀ x y, ConnectedComponents.mk x = ConnectedComponents.mk y → code x = code y)
    (n : ℕ) (labels : Fin n → A) (hi : Injective labels)
    (hz : ∀ i, ∃ y, code y = labels i) : (n : Cardinal) ≤ Cardinal.mk (CenteredComponents s Q) := by
  choose y hy using hz
  have hh : Injective (fun i => ConnectedComponents.mk (y i)) := by
    intro i j h
    exact hi ((hy i).symm.trans ((sep _ _ h).trans (hy j)))
  simpa only [Cardinal.mk_fin] using Cardinal.mk_le_of_injective hh

end Chambers.Hopf
