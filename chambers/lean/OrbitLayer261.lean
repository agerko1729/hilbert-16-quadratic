import Encoded261

/-! Layers indexed by the total and marked nest size. The
elements are components of the full centered family. -/
open Function Set
noncomputable section
namespace Chambers.Affine
variable {s : ℝ} {Q : ℕ∞ × ℕ∞ → Prop} {z : ℕ∞ × ℕ∞}

def layer (s : ℝ) (Q : ℕ∞ × ℕ∞ → Prop) (z : ℕ∞ × ℕ∞) : Set (CenteredComponents s Q) :=
  {c | ∃ x : sourceFields s Q, ConnectedComponents.mk x = c ∧ sizes x 0 = z}

def bins (s : ℝ) (Q : ℕ∞ × ℕ∞ → Prop) (z : ℕ∞ × ℕ∞) := Cardinal.mk (layer s Q z)

theorem bins_le : bins s Q z ≤ Cardinal.mk (CenteredComponents s Q) :=
  Cardinal.mk_le_of_injective (Subtype.val_injective (p:=fun x => x ∈ layer s Q z))

theorem disjoint_layers {u v : ℕ∞ × ℕ∞} (h : u ≠ v) : Disjoint (layer s Q u) (layer s Q v) := by
  apply Set.disjoint_left.mpr
  rintro c ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
  have ht := congrArg Prod.snd (Hopf.row_eq (hx.trans hy.symm))
  exact h ht

theorem layer_lower {A : Type} (code : sourceFields s Q → A)
    (sep : ∀ x y, ConnectedComponents.mk x = ConnectedComponents.mk y → code x = code y)
    (n : ℕ) (labels : Fin n → A) (hi : Injective labels)
    (hz : ∀ i, ∃ y, code y = labels i ∧ sizes y 0 = z) : (n : Cardinal) ≤ bins s Q z := by
  choose y hy hsz using hz
  let ψ : Fin n → layer s Q z := fun i => ⟨ConnectedComponents.mk (y i),y i,rfl,hsz i⟩
  have hh : Injective ψ := by
    intro i j h
    exact hi ((hy i).symm.trans ((sep _ _ (congrArg Subtype.val h)).trans (hy j)))
  simpa only [Cardinal.mk_fin,bins] using Cardinal.mk_le_of_injective hh

end Chambers.Affine
