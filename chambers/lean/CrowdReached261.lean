import CrowdInward261
import CrowdWork261

/-! Comparison at the same normalized potential and access to the simultaneous
ordinary Hopf locus in the four-equilibrium oval sector. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd
theorem Roots.matchB {w : Binest.Data} {d : ℝ} (h : Roots w) (hd : d∈Ioc 0 w.B)
    (hs : 0≤surplus (Crowd.closer w d)) (hf : freq w≤w.P*w.X) : Match w (Crowd.closer w d) := by
  intro v hv b hb he
  have hu := h.closer hd.1
  rcases h.ordered hd hv hb he with hl|⟨rfl,rfl⟩|hl
  · exact h.outside hd ⟨hv.1,hl.2⟩ hb.1 hl.1 hs he
  · exact h.at_sheet hd hs
  have h₁ : v∈Ioo w.A w.X := ⟨hl.1,hv.2⟩
  have h₂ : b∈Ioo w.A w.X := ⟨hl.1.trans_le hl.2,hb.2⟩
  have hr := hu.ratio_eq h₂
  rw [he] at hr
  have hr' : remain (Crowd.closer w d) b=remain w v := by
    nlinarith only [hr,h.ratio_eq h₁,h.remaining h₁,hu.remaining h₂]
  rw [hu.inner_eq h₂,h.inner_eq h₁,hr',he]
  have h₃ := (h.at_fixed hd h₂).trans (h.inward (hs.trans (h.surplus_le hd)) hf h₁ h₂ hl.2)
  exact mul_le_mul_of_nonneg_left h₃ (div_pos (mul_pos (by norm_num) (h.pos_theta hv hl.1))
    (mul_pos h.lo (h.remaining h₁))).le

theorem advance : Advance := by
  intro w h hc ht d hd hs
  have hu := h.closer hd.1
  have ho := h.ovalB hc.toOval hd
  obtain ⟨K,hK,ha⟩ := hc.top.showUp.resolve_left (fun he=>(h.active ht).ne' ((field_trace _ _).symm.trans he))
  have old : Binest.Circle (C w) w.a K := ⟨hK,ha,hc.top.zero⟩
  have hm := h.matchB hd hs.le (h.finishes old).le
  exact hu.both ho le_rfl (h.transfer hu ho rfl rfl (hu.active hs)
    (h.focalB old.focus hd hs.le) old _ (h.transport hu hm rfl rfl K))
theorem reached {x : Dual.Fields 1} (hl : leadingTag x=2) (hv : (Zeros.saddles x).ncard≠0) :
    ConnectedComponents.mk x∈Dual.Tied.subset 1 :=
  wedge_cover (fun _ _ _ h ht=> entry (makes_hook advance) h ht) hl hv
end Chambers.Fence.Crowd
