import Empty261
import SaddleChamber261
import Config261

/-! Exactly three full chambers have no equilibrium of positive
index in the affine chart. -/
open Set
noncomputable section
namespace Chambers

def noPositiveComponents : Set (ConnectedComponents U) :=
  {c | ∃ f : ↥U, (config f).1 = 0 ∧ ConnectedComponents.mk f = c}

theorem no_positive_cases {f : Coeff} (hf : f ∈ U) :
    (config f).1 = 0 ↔ NoAffine f ∨ f ∈ SaddleForm.domain := by
  have hz := Zeros.split_count hf
  change (Zeros.sources f).ncard + (Zeros.sinks f).ncard = 0 ↔ _
  constructor
  · intro h
    have hi := (Zeros.profile_index hf).2
    have hl := leadingTag_cases f
    have hs : (Zeros.saddles f).ncard = 0 ∨ (Zeros.saddles f).ncard = 2 := by omega
    rcases hs with hs|hs
    · left; apply (NoAffine.iff_count hf).mpr; omega
    · right
      apply SaddleForm.domain_of_counts hf
      simp only [Zeros.counts,Prod.mk.injEq]
      omega
  · rintro (h|h)
    · have he := (NoAffine.iff_count hf).mp h
      omega
    · have he := congrArg (fun p : Profile => p.2.2.1 + p.2.2.2)
          (SaddleForm.profile_of_domain h)
      exact he

theorem no_orbit_without_positive {f : Coeff} (hf : f ∈ U)
    (hp : (config f).1 = 0) {z : ℝ → Space} {T : ℝ} : ¬ ClosedOrbit f z T := by
  rcases (no_positive_cases hf).mp hp with hn|hs
  · exact hn.no_orbit hf
  · exact SaddleForm.no_closed_orbit hs

theorem noPositive_components_eq : noPositiveComponents =
    insert (ConnectedComponents.mk (⟨SaddleForm.base,SaddleForm.subset_U SaddleForm.base_mem⟩ : U))
      noAffineComponents := by
  ext c
  simp only [Set.mem_insert_iff]
  constructor
  · rintro ⟨f,hf,rfl⟩
    rcases (no_positive_cases f.2).mp hf with ha|hs
    · exact .inr ⟨f,ha,rfl⟩
    · exact .inl ((SaddleForm.same_component f).2 (SaddleForm.profile_of_domain hs))
  · rintro (rfl | ⟨f,hf,rfl⟩)
    · let z : U := ⟨SaddleForm.base, SaddleForm.subset_U SaddleForm.base_mem⟩
      exact ⟨z,(no_positive_cases z.2).mpr (.inr SaddleForm.base_mem),rfl⟩
    · exact ⟨f,(no_positive_cases f.2).mpr (.inl hf),rfl⟩

theorem exactly_three_without_positive : noPositiveComponents.encard = 3 := by
  let f : U := ⟨SaddleForm.base,SaddleForm.subset_U SaddleForm.base_mem⟩
  have he : ConnectedComponents.mk f ∉ noAffineComponents := by
    rintro ⟨g,hg,he⟩
    have hf := (NoAffine.iff_count f.2).mp ((NoAffine.invariant he).mp hg)
    have hc := SaddleForm.count_zeros SaddleForm.base_mem
    change (zeros SaddleForm.base).ncard = 0 at hf
    omega
  rw [noPositive_components_eq,Set.encard_insert_of_notMem he,exactly_two_without_zeros]
  norm_num

end Chambers
