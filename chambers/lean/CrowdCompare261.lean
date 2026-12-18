import CrowdCode261
import SecRow261
import HyperNear261

/-! Marked chambers may be compared after any combination
of a reflection and time reversal. The decomposition into the
marked spaces is injective. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
open Offset (Raw)
variable {f g v : Coeff} {p : Raw}
def Compares (f g : Coeff) := ∃i,JoinedIn U (orient i f) g

theorem compare_join (h : JoinedIn U f g) : Compares f g := ⟨(false,false),h⟩
namespace Compares
theorem onward (h : Compares f g) (k : JoinedIn U g v) : Compares f v := by
  obtain ⟨i,h⟩ := h
  exact ⟨i,h.trans k⟩
theorem regular (h : Compares f g) : g∈U := by obtain ⟨_,h⟩ := h;exact h.target_mem
theorem neg (h : Compares f g) : Compares f (-g) := by
  obtain ⟨⟨a,b⟩,h⟩ := h
  refine ⟨(!a,b),?_⟩
  have hh := orient_joined (true,false) h
  cases a <;> cases b <;> simpa [orient,reflect_neg] using hh
theorem flip (h : Compares f g) : Compares f (reflect g) := by
  obtain ⟨⟨a,b⟩,h⟩ := h
  refine ⟨(a,!b),?_⟩
  have hh := orient_joined (false,true) h
  cases b <;> simpa [orient,reflect_twice] using hh
theorem swap (h : Compares f p.make) : Compares f (opp p).make := by
  have a := opp_frame p
  rw [neg_one_smul] at a
  exact h.neg.onward (a.joined (by norm_num [determinant,wedge,Id2]) h.neg.regular)
theorem kind (h : Compares f g) : profile g=profile f ∨ profile g=Node.swapSign (profile f) := by
  obtain ⟨⟨a,b⟩,h⟩ := h
  have he := (profile_eq (mk_eq_of_joined h.joined_subtype)).symm
  cases a <;> cases b <;> simp only [orient,Bool.false_eq_true,↓reduceIte,SecWeak.profile_flip,Node.neg_profile] at he
  all_goals first | exact .inl he | exact .inr he
theorem count (h : Compares f g) : (field g).cycles.encard=(field f).cycles.encard := by
  obtain ⟨i,h⟩ := h
  exact (Parity.count_join h).symm.trans (congrArg Prod.fst (sizes_orient i f 0))
theorem same {x y : SecWeak.Row} (h : Compares x.val g) (k : Compares y.val g) :
    ConnectedComponents.mk x=ConnectedComponents.mk y := by
  obtain ⟨i,h⟩ := h
  obtain ⟨j,k⟩ := k
  have he : ConnectedComponents.mk (display i x)=ConnectedComponents.mk (display j y) :=
    mk_eq_of_joined (h.trans k.symm).joined_subtype
  rw [←(display_cont _).connectedComponentsMap_mk x,←(display_cont _).connectedComponentsMap_mk y] at he
  have hh := Capture.upper.expand_bijective.1 (a₁:=.inr (.inl (i,.inl (ConnectedComponents.mk x))))
    (a₂:=.inr (.inl (j,.inl (ConnectedComponents.mk y)))) he
  exact Sum.inl.inj (congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj hh)))
end Compares
end Chambers.Fence.Crowd
