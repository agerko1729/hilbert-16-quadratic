import DuetReach261
import DuetPath261
import VacantRow261

/-! Exhaustion for the two vacant opposite-stability profiles
with just one real angular direction. -/
open Set
noncomputable section
namespace Chambers.Duet
open Row
variable {w : Row} {f : Coeff} {n : ℕ}

theorem Row.Good.profile_of (h : Good w) (he : leadingTag w.form = 2-(n:ℤ)) :
    profile w.form = (1,n,1,1) := by
  have hs : (Zeros.sources w.form).ncard = 1 := by simp [h.pair.sources]
  have ht : (Zeros.sinks w.form).ncard = 1 := by simp [h.pair.sinks]
  have hi := (Zeros.profile_index h.regular).2
  have hh : (Zeros.saddles w.form).ncard = n := by omega
  simp [profile,Zeros.counts,h.toShape.infinity.2,hs,ht,hh]

theorem small_row : profile small.form = (1,0,1,1) := by
  apply Good.profile_of small_good
  norm_num [leadingTag,small,base,form,Binary.leadingClass,Binary.resultant,Binary.orient]

theorem large_row : profile large.form = (1,2,1,1) := by
  apply Good.profile_of large_good
  norm_num [leadingTag,large,base,form,Binary.leadingClass,Binary.resultant,Binary.orient]

theorem joined_profile {f g : Coeff} (h : JoinedIn U f g) : profile f = profile g :=
  profile_eq (a:=⟨f,h.source_mem⟩) (b:=⟨g,h.target_mem⟩) (Node.component_of_joined h)

theorem reach_row (h : f ∈ U) (hv : Wheel.NoOrbit f) (he : profile f = (1,n,1,1)) :
    (n = 0 ∧ JoinedIn U f small.form) ∨ (n = 2 ∧ JoinedIn U f large.form) := by
  obtain ⟨w,hw,hj⟩ := reaches h hv (congrArg Prod.fst he)
    (congrArg (fun r => r.2.2.1) he) (congrArg (fun r => r.2.2.2) he)
  rcases hw.joined with hs|hs
  · have ht := hj.trans hs
    exact .inl ⟨congrArg (fun r => r.2.1) (he.symm.trans ((joined_profile ht).trans small_row)),ht⟩
  have ht := hj.trans hs
  exact .inr ⟨congrArg (fun r => r.2.1) (he.symm.trans ((joined_profile ht).trans large_row)),ht⟩

theorem empty_small : (vacantRow (1,0,1,1)).encard = 1 := by
  let g : U := ⟨small.form,small_good.regular⟩
  have hs : vacantRow (1,0,1,1) = {ConnectedComponents.mk g} := by
    apply vacantRow_single g small_good.vacant small_row
    intro f hv he
    rcases reach_row f.2 hv he with hs|hs
    · exact hs.2
    omega
  rw [hs,encard_singleton]

theorem empty_large : (vacantRow (1,2,1,1)).encard = 1 := by
  let g : U := ⟨large.form,large_good.regular⟩
  have hs : vacantRow (1,2,1,1) = {ConnectedComponents.mk g} := by
    apply vacantRow_single g large_good.vacant large_row
    intro f hv he
    rcases reach_row f.2 hv he with hs|hs
    · omega
    exact hs.2
  rw [hs,encard_singleton]

theorem exactly_two_one_direction : (vacantRow (1,0,1,1) ∪ vacantRow (1,2,1,1)).encard = 2 := by
  rw [encard_union_eq (vacantRow_disjoint (by decide)),empty_small,empty_large]
  norm_num

end Chambers.Duet
