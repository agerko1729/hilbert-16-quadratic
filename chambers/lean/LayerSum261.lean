import OrbitLayer261

/-! Add lower bounds on layers inside the *same* space of
components. This needs disjointness, not a classification. -/
open Set
noncomputable section
namespace Chambers.Affine
variable {s : ℝ} {Q : ℕ∞ × ℕ∞ → Prop} {a b c : ℕ∞ × ℕ∞}

theorem bins_two (h : a ≠ b) :
    bins s Q a + bins s Q b ≤ Cardinal.mk (CenteredComponents s Q) := by
  rw [bins,bins,←Cardinal.mk_union_of_disjoint (disjoint_layers h)]
  exact Cardinal.mk_subtype_le _

theorem bins_three (h : a ≠ b) (g : a ≠ c) (j : b ≠ c) :
    bins s Q a + bins s Q b + bins s Q c ≤ Cardinal.mk (CenteredComponents s Q) := by
  have he : Disjoint (layer s Q a ∪ layer s Q b) (layer s Q c) :=
    (disjoint_layers g).sup_left (disjoint_layers j)
  rw [bins,bins,bins,←Cardinal.mk_union_of_disjoint (disjoint_layers h),
    ←Cardinal.mk_union_of_disjoint he]
  exact Cardinal.mk_subtype_le _

end Chambers.Affine
