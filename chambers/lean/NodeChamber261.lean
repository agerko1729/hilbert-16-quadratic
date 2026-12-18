import Source261
import Nonfocal261
import NoPositive261

/-! Exactly six chambers of U contain a one-node field. This is a
count of chambers meeting the specified set; it does not rule out
additional chambers that contain only foci. -/
open Set
noncomputable section
namespace Chambers.Node
open Chambers.Affine

theorem neg_nofocus {f : Coeff} (h : Nonfocal f) : Nonfocal (-f) := by
  intro p hp
  rw [neg_vel,neg_eq_zero] at hp
  rw [neg_det,neg_tr,neg_sq]
  exact h p hp

theorem nonfocal {f : Coeff} (h : f ∈ algebraic) : Nonfocal f := by
  rcases h.2 with ⟨p,hp⟩|⟨p,hp⟩
  · exact hp.nonfocal
  · simpa using neg_nofocus hp.nonfocal

theorem subset_U : algebraic ⊆ U := algebraic_sub_of_source fun _ _ => locus_regular

theorem one_positive {f : Coeff} (h : f ∈ algebraic) : (config f).1 = 1 := by
  obtain ⟨i,hi⟩ := covered h
  rw [config,profile_region hi]
  fin_cases i <;> rfl

theorem no_orbit {f : Coeff} (h : f ∈ algebraic) {z : ℝ → Space} {T : ℝ} :
    ¬ ClosedOrbit f z T :=
  (nonfocal h).clear h.1 (simple_of_mem (subset_U h)) |>.no_orbit

theorem find_source {f : Coeff} (hf : f ∈ U) (hp : (Zeros.sources f).ncard = 1)
    (hn : (Zeros.sinks f).ncard = 0) : ∃ p, Source f p := by
  obtain ⟨p,he⟩ := ncard_eq_one.mp hp
  have hh : p ∈ Zeros.sources f := by simp [he]
  have hz := Zeros.finite (regular_of_mem hf) (simple_of_mem hf)
  have hs : Zeros.sinks f = ∅ := (ncard_eq_zero (hz.subset fun _ h' => h'.1)).mp hn
  refine ⟨p,hh.1,hh.2.1,hh.2.2,?_⟩
  intro z h₀ hne
  rcases lt_or_gt_of_ne (simple_of_mem hf z h₀) with h|h
  · exact h
  rcases lt_or_gt_of_ne (trace_ne_zero hf z h₀ h) with ht|ht
  · have h' : z ∈ Zeros.sinks f := ⟨h₀,h,ht⟩
    simp [hs] at h'
  · have h' : z ∈ Zeros.sources f := ⟨h₀,h,ht⟩
    simp [he,hne] at h'

theorem find_one {f : Coeff} (hf : f ∈ U) (hp : (config f).1 = 1) :
    (∃ p, Source f p) ∨ ∃ p, Source (-f) p := by
  change (Zeros.sources f).ncard + (Zeros.sinks f).ncard = 1 at hp
  by_cases hs : (Zeros.sources f).ncard = 1
  · exact .inl (find_source hf hs (by omega))
  have hn := neg_profile f
  have he : (Zeros.sources (-f)).ncard = (Zeros.sinks f).ncard := congrArg (fun r => r.2.2.1) hn
  have he' : (Zeros.sinks (-f)).ncard = (Zeros.sources f).ncard := congrArg (fun r => r.2.2.2) hn
  exact .inr (find_source ((neg_U _).mpr hf) (by omega) (by omega))

theorem algebraic_iff {f : Coeff} (hf : f ∈ U) :
    f ∈ algebraic ↔ (config f).1 = 1 ∧ Nonfocal f := by
  constructor
  · exact fun h => ⟨one_positive h,nonfocal h⟩
  rintro ⟨hp,hn⟩
  have hi : ¬badInfinity f := fun hx => no_event hf (.inr (.inl hx))
  have hm {g : Coeff} (h : Nonfocal g) {p : Plane} (hp : Source g p) : At g p :=
    ⟨hp.1,hp.2.1,hp.2.2.1,h p hp.1,hp.2.2.2⟩
  rcases find_one hf hp with ⟨p,hp⟩|⟨p,hp⟩
  · exact ⟨hi,.inl ⟨p,hm hn hp⟩⟩
  · exact ⟨hi,.inr ⟨p,hm (neg_nofocus hn) hp⟩⟩

theorem chamber_iff {f g : ↥U} (hf : f.val ∈ algebraic) (hg : g.val ∈ algebraic) :
    ConnectedComponents.mk f = ConnectedComponents.mk g ↔ profile f = profile g :=
  ⟨profile_eq,fun h => component_of_joined ((joined hf hg h).mono subset_U)⟩

theorem disjoint_zero : Disjoint noPositiveComponents (meeting U) := by
  apply Set.disjoint_left.mpr
  rintro c ⟨f,hf,hf'⟩ ⟨g,hg,hg'⟩
  have he := congrArg Prod.fst (config_eq (hf'.trans hg'.symm))
  have hp := one_positive hg
  omega

theorem exactly_six_meeting_node : (meeting U).encard = 6 := chamber_transfer subset_U

theorem exactly_nine_meeting_zero_or_node :
    (noPositiveComponents ∪ meeting U).encard = 9 := by
  rw [Set.encard_union_eq disjoint_zero,exactly_three_without_positive,exactly_six_meeting_node]
  norm_num

end Chambers.Node
