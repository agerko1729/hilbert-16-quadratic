import SkiesCases261

/-! The all-source row is connected. Multiple cycles in a
single nest require the central mark. -/
open Set Function
noncomputable section
namespace Chambers.Skies
open Chambers.Affine Wheel Chart Trine.Data.Roots
variable {x y : Family} {b : Bool}

theorem East.row (h : East x b) : profile x=(if b then (3,1,3,0) else (3,1,2,1)) ∧ sizes x 0=(1,1) := by
  obtain ⟨i,w,h,he⟩ := h
  have ht := h.roots.pos_east h.occ
  have hp := h.roots.after_gate (h.roots.right_needs (Binest.occ_present h.occ)).1.le
  have hu := (h.roots.inner hp).1
  refine ⟨?_,h.single h.roots.signed_east⟩
  rw [h.source ht,h.roots.picture h.regular,cardSource,bit_pos ht,bit_pos hu,h.roots.west_sign]
  cases b
  · rw [bit_neg (div_neg_of_neg_of_pos he h.roots.posA)];rfl
  rw [bit_pos (div_pos he h.roots.posA)];rfl

theorem West.row (h : West x b) : profile x=(if b then (3,1,2,1) else (3,1,1,2)) ∧ sizes x 0=(1,1) := by
  obtain ⟨i,w,h,he⟩ := h
  have ht := h.roots.neg_west h.occ
  have hp := h.roots.after_gate (h.roots.left_needs (Binest.occ_present h.occ)).1.le
  have hu := (h.roots.inner hp).1
  refine ⟨?_,h.single h.roots.signed_west⟩
  rw [h.sink ht,h.roots.picture h.regular,cardSource,bit_neg ht,bit_pos hu,h.roots.east_sign]
  cases b
  · rw [bit_pos (div_pos he h.roots.v)];rfl
  rw [bit_neg (div_neg_of_neg_of_pos he h.roots.v)];rfl

theorem Middle.row (h : Middle x) : profile x=(3,1,2,1) := by
  obtain ⟨i,w,h⟩ := h
  obtain ⟨_,hl,hr⟩ := h.roots.central h.occ
  rcases lt_or_gt_of_ne (occupied_trace h.regular h.occ) with ht|ht
  · rw [h.sink ht,h.roots.picture h.regular,cardSource,bit_neg ht,bit_neg hl,bit_pos hr];rfl
  rw [h.source ht,h.roots.picture h.regular,cardSource,bit_pos ht,bit_neg hl,bit_pos hr]

theorem Pop.multiple (h : Pop x) (hv : sizes x 0≠(1,1)) : Middle x := by
  rcases h.cases with h|h|h|h|h
  · exact h
  all_goals exact (hv h.row.2).elim

theorem all_sources (h : profile x=(3,1,3,0)) : East x true := by
  rcases (Pop.from_profile x.2.1 h rfl).cases with h'|h'|h'|h'|h'
  · rw [h'.row] at h;norm_num at h
  · rw [h'.row.1] at h;norm_num at h
  · rw [h'.row.1] at h;norm_num at h
  · exact h'
  rw [h'.row.1] at h;norm_num at h

theorem all_connected (h : profile x=(3,1,3,0)) (g : profile y=(3,1,3,0)) :
    ConnectedComponents.mk x=ConnectedComponents.mk y := (all_sources h).join (all_sources g)

theorem one_source (h : profile x=(3,1,1,2)) : West x false := by
  rcases (Pop.from_profile x.2.1 h rfl).cases with h'|h'|h'|h'|h'
  · rw [h'.row] at h;norm_num at h
  · rw [h'.row.1] at h;norm_num at h
  · exact h'
  · rw [h'.row.1] at h;norm_num at h
  rw [h'.row.1] at h;norm_num at h

theorem two_sources (h : profile x=(3,1,2,1)) : West x true ∨ East x false ∨ Middle x := by
  rcases (Pop.from_profile x.2.1 h rfl).cases with h'|h'|h'|h'|h'
  · exact .inr (.inr h')
  · exact .inl h'
  · rw [h'.row.1] at h;norm_num at h
  · rw [h'.row.1] at h;norm_num at h
  exact .inr (.inl h')

end Chambers.Skies