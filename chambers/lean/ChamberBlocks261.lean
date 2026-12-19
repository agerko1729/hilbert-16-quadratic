import ChamberShell261
import SectorThirteen261
import CrowdNine261

open Set Function
noncomputable section
namespace Chambers
open Chambers.Affine
namespace ByCount
variable {s:ℝ} {Q:ℕ∞×ℕ∞→Prop} {n:ℕ∞}

theorem sublayer (k:ℕ∞):layer s Q (n,k)⊆front s Q n:=by
  rintro _ ⟨y,rfl,h⟩
  exact ⟨y,rfl,congrArg Prod.fst h⟩
theorem single (s:ℝ) (n:ℕ∞):block s equalCounts n=bins s equalCounts (n,n):=by
  have he:front s equalCounts n=layer s equalCounts (n,n):=by
    refine Subset.antisymm ?_ (sublayer n)
    rintro _ ⟨y,rfl,h⟩
    have ht:(sizes y 0).1=(sizes y 0).2:=y.2.2.2.2.2.2
    exact ⟨y,rfl,Prod.ext h (ht.symm.trans h)⟩
  rw [block,bins,he]
theorem no_single (s:ℝ) (h₁:n≠1) (h₂:n≠2) (h₃:n≠3):block s equalCounts n=0:=by
  have he:front s equalCounts n=∅:=by
    apply eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨x,_,hx⟩
    rcases OneOrbit.Plus.options x with h|h|h <;> rw [h] at hx
    ·exact h₁ hx.symm
    ·exact h₂ hx.symm
    exact h₃ hx.symm
  simp [block,he]
theorem no_dual (s:ℝ) (h₂:n≠2) (h₃:n≠3) (h₄:n≠4):block s unequalCounts n=0:=by
  have he:front s unequalCounts n=∅:=by
    apply eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨x,_,hx⟩
    rcases Dual.possibilities x with h|h|h|h|h <;> rw [h] at hx
    ·exact h₂ hx.symm
    ·exact h₃ hx.symm
    ·exact h₃ hx.symm
    ·exact h₄ hx.symm
    exact h₄ hx.symm
  simp [block,he]
theorem dual₂ (s:ℝ):block s unequalCounts 2=bins s unequalCounts (2,1):=by
  have he:front s unequalCounts 2=layer s unequalCounts (2,1):=by
    refine Subset.antisymm ?_ (sublayer 1)
    rintro _ ⟨y,rfl,h⟩
    rcases Dual.possibilities y with k|k|k|k|k
    ·exact ⟨y,rfl,k⟩
    all_goals rw [k] at h;norm_num at h
  rw [block,bins,he]
theorem dual₃ (s:ℝ):block s unequalCounts 3=bins s unequalCounts (3,2)+bins s unequalCounts (3,1):=by
  have he:front s unequalCounts 3=layer s unequalCounts (3,2)∪layer s unequalCounts (3,1):=by
    refine Subset.antisymm ?_ (union_subset (sublayer _) (sublayer _))
    rintro _ ⟨y,rfl,h⟩
    rcases Dual.possibilities y with k|k|k|k|k <;> first | exact .inl ⟨y,rfl,k⟩ | exact .inr ⟨y,rfl,k⟩ | rw [k] at h;norm_num at h
  rw [block,bins,bins,he,Cardinal.mk_union_of_disjoint (disjoint_layers (by norm_num))]

theorem dual₄ (s:ℝ):block s unequalCounts 4=bins s unequalCounts (4,3)+bins s unequalCounts (4,1):=by
  have he:front s unequalCounts 4=layer s unequalCounts (4,3)∪layer s unequalCounts (4,1):=by
    refine Subset.antisymm ?_ (union_subset (sublayer _) (sublayer _))
    rintro _ ⟨y,rfl,h⟩
    rcases Dual.possibilities y with k|k|k|k|k <;> first | exact .inl ⟨y,rfl,k⟩ | exact .inr ⟨y,rfl,k⟩ | rw [k] at h;norm_num at h
  rw [block,bins,bins,he,Cardinal.mk_union_of_disjoint (disjoint_layers (by norm_num))]
end ByCount

end Chambers
