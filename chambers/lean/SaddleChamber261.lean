import TwoSaddles261
import SaddlePath261
import Profiles261

/-! The profile (three projective directions, two finite saddle
points, no sources or sinks) specifies the saddle-pair family. -/
open Set Function
noncomputable section
namespace Chambers.SaddleForm

theorem profile_of_domain {f : Coeff} (h : f ∈ domain) : profile f = (3,2,0,0) := by
  have ha : angularTag f = 3 := by
    exact ite_eq_left (negative_delta_pos f h.2)
  have hb : Zeros.saddles f = zeros f := by
    ext p
    exact ⟨fun hp => hp.1,fun hp => ⟨hp,h.1 _ hp⟩⟩
  have hc : Zeros.sources f = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact (h.1 p hp.1).not_gt hp.2.1
  have hd : Zeros.sinks f = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact (h.1 p hp.1).not_gt hp.2.1
  simp [profile,Zeros.counts,ha,hb,hc,hd,count_zeros h]

theorem domain_of_counts {f : Coeff} (hf : f ∈ U)
    (h : Zeros.counts f = (2,0,0)) : f ∈ domain := by
  have hs : (Zeros.saddles f).ncard = 2 := congrArg Prod.fst h
  have hp : (Zeros.sources f).ncard = 0 := congrArg (fun a => a.2.1) h
  have hn : (Zeros.sinks f).ncard = 0 := congrArg (fun a => a.2.2) h
  have hz := Zeros.finite (regular_of_mem hf) (simple_of_mem hf)
  have hpe : Zeros.sources f = ∅ := (ncard_eq_zero (hz.subset fun _ h' => h'.1)).mp hp
  have hne : Zeros.sinks f = ∅ := (ncard_eq_zero (hz.subset fun _ h' => h'.1)).mp hn
  constructor
  · intro p he
    rcases lt_or_gt_of_ne (simple_of_mem hf _ he) with hd|hd
    · exact hd
    rcases lt_or_gt_of_ne (trace_ne_zero hf _ he hd) with ht|ht
    · have he' : p ∈ Zeros.sinks f := ⟨he,hd,ht⟩
      simp [hne] at he'
    · have he' : p ∈ Zeros.sources f := ⟨he,hd,ht⟩
      simp [hpe] at he'
  · have hh := (Zeros.profile_index hf).2
    rw [hp,hn,hs] at hh
    omega

theorem profile_iff {f : Coeff} (hf : f ∈ U) :
    profile f = (3,2,0,0) ↔ f ∈ domain :=
  ⟨fun h => domain_of_counts hf (congrArg Prod.snd h),profile_of_domain⟩



theorem same_component (f : ↥U) :
    ConnectedComponents.mk f = ConnectedComponents.mk (⟨base,subset_U base_mem⟩ : U) ↔
    profile f = (3,2,0,0) := by
  constructor
  · intro he
    exact (profile_eq he).trans (profile_of_domain base_mem)
  · intro he
    have hg := (joined ((profile_iff f.2).mp he)).symm.mono subset_U
    exact (coefficient_paths _ _).mp hg.joined_subtype

theorem component_eq_domain :
    connectedComponent (⟨base,subset_U base_mem⟩ : U) = {p : U | p.val ∈ domain} := by
  ext p
  rw [←ConnectedComponents.coe_eq_coe',same_component,profile_iff p.2]
  rfl

/-- Exactly one chamber has two finite saddles and no finite
positive-index equilibrium. Its angular count is automatically three. -/
theorem unique_chamber :
    ∃! c : ConnectedComponents U, ∃ f : U, Zeros.counts f = (2,0,0) ∧
      ConnectedComponents.mk f = c := by
  let u : U := ⟨base,subset_U base_mem⟩
  have hb : Zeros.counts u = (2,0,0) := congrArg Prod.snd (profile_of_domain base_mem)
  refine ⟨_,⟨u,hb,rfl⟩,?_⟩
  rintro c ⟨f,hf,rfl⟩
  exact (same_component f).mpr (profile_of_domain (domain_of_counts f.2 hf))

end Chambers.SaddleForm

