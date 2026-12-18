import SingleNormalize261

/-! In the vacant one-direction locus of leading degree two,
both stability signs must occur. -/
open Set
noncomputable section
namespace Chambers.Single
open Chambers.Affine Chart Wheel
variable {f : Coeff}

theorem Regime.impossible (hf : Regime f) : False := by
  obtain ⟨g,h,hr,ha⟩ := hf.reduce
  obtain ⟨hk,ht,hc,hv⟩ := h.signs hr
  rcases lt_or_gt_of_ne ha with ha|ha
  · have hp : Model (reflect g) := by
      refine ⟨(reflect_U g).mpr h.mem,?_,hk,ht,hc,neg_pos.mpr ha,?_,?_⟩
      · simpa [Rect,reflect] using hr
      · intro v hy
        have he : ang (reflect g) v = ang g (-v.1,v.2) := by
          simp [ang,hom,reflect]; ring
        rw [he]
        exact hv _ hy
      intro p hp hd
      have he : vel g (flipY p) = 0 := by
        unfold vel at hp ⊢
        rw [←reflect_twice g,reflect_hom,hp,flipY_zero]
      rw [←flipY_twice p,reflect_tr]
      rw [←flipY_twice p,reflect_det] at hd
      exact h.finite _ he hd
    apply hp.nonvacant
    intro z T hz
    have he := (reflect_frame (reflect g)).orbit hz
    rw [reflect_twice] at he
    exact h.vacant _ _ he
  exact (show Model g from ⟨h.mem,hr,hk,ht,hc,ha,hv,h.finite⟩).nonvacant h.vacant

theorem counts (hf : f ∈ U) (hn : NoOrbit f) (h₁ : angularTag f = 1) (h₂ : leadingTag f = 2) :
    0 < (Zeros.sources f).ncard ∧ 0 < (Zeros.sinks f).ncard := by
  have ht : 0 < (Zeros.sinks f).ncard := Nat.pos_of_ne_zero fun he =>
    Regime.impossible ⟨hf,hn,h₁,h₂,he⟩
  have hg := (neg_U f).mpr hf
  have he := Node.neg_profile f
  have ha : angularTag (-f) = 1 := (congrArg Prod.fst he).trans h₁
  have hP : (Zeros.sources (-f)).ncard = (Zeros.sinks f).ncard := congrArg (fun r => r.2.2.1) he
  have hN : (Zeros.sinks (-f)).ncard = (Zeros.sources f).ncard := congrArg (fun r => r.2.2.2) he
  have hS : (Zeros.saddles (-f)).ncard = (Zeros.saddles f).ncard := congrArg (fun r => r.2.1) he
  have hl : leadingTag (-f) = 2 := by
    have hu := (Zeros.profile_index hf).2
    have hv := (Zeros.profile_index hg).2
    omega
  exact ⟨Nat.pos_of_ne_zero fun hh => Regime.impossible ⟨hg,hn.neg,ha,hl,hN.trans hh⟩,ht⟩

theorem both (hf : f ∈ U) (hn : NoOrbit f) (h₁ : angularTag f = 1) (h₂ : leadingTag f = 2) :
    (Zeros.sources f).Nonempty ∧ (Zeros.sinks f).Nonempty := by
  obtain ⟨hs,ht⟩ := counts hf hn h₁ h₂
  have he := Zeros.finite (regular_of_mem hf) (simple_of_mem hf)
  exact ⟨(ncard_pos (he.subset fun _ hp => hp.1)).mp hs,
    (ncard_pos (he.subset fun _ hp => hp.1)).mp ht⟩

end Chambers.Single