import SkiesMiddleResidue261
import SctTransfer261

/-! Pulling back the two-root return comparisons. -/
open Set Function
noncomputable section
namespace Chambers.Skies.Median.Pole.Usable
open Chambers.Affine Chart Wheel Trine
variable {w : Data} {p : Pole w} (h : p.Usable)
include h

theorem smooth : ContDiff ℝ 3 (p.frame h.root).conjugacy.map := by
  change ContDiff ℝ 3 (fun z=>act p.M z+p.off)
  unfold act;fun_prop
omit h in
theorem both_smooth (v : p.c.BothRoots) : ContDiff ℝ 3 v.change.map := by
  change ContDiff ℝ 3 (fun z:Plane=>v.matrix.apply z+0)
  unfold FourCycles.Perko.Mat.apply;fun_prop

theorem pulls (hf : Fence.Strict p.c.field p.center) : Fence.Strict (field w.f) w.q := by
  unfold c at hf;rw [←Tests.spec] at hf
  exact Fence.Strict.pull (p.frame h.root).conjugacy zero_lt_one h.smooth hf
theorem repels (ht : tr w.f w.q<0) (hm : w.m<0) : Sct.Expels (field w.f) w.q := by
  have he : Sct.Expels p.c.field p.center := by
    by_cases hv : p.c.HasOrbit p.center
    swap;exact fun _ hs _ _ hr=> (hv ⟨_,hr.1,hs⟩).elim
    obtain ⟨v⟩ := h.roots hv
    apply Sct.Expels.pull v.change (inv_pos.mpr (h.time_pos v)) (both_smooth v)
    apply Sct.below_repels (h.reg v) h.pos h.small ((h.score v).mpr hm) (v.change.equilibrium h.fix)
    · rw [v.ordinate];exact div_pos h.level v.hr
    rw [v.trace,h.rate];exact div_neg_of_neg_of_pos ht (h.time_pos v)
  unfold c at he;rw [←Tests.spec] at he
  exact Sct.Expels.pull (p.frame h.root).conjugacy zero_lt_one h.smooth he
theorem contracts (ht : 0<tr w.f w.q) (hm : 0≤w.m) : Fence.Strict (field w.f) w.q := by
  apply h.pulls
  by_cases hv : p.c.HasOrbit p.center
  swap;exact fun _ hs _ _ hr=> (hv ⟨_,hr.1,hs⟩).elim
  obtain ⟨v⟩ := h.roots hv
  apply Fence.Strict.pull v.change (inv_pos.mpr (h.time_pos v)) (both_smooth v)
  apply Fence.double_source (h.reg v) h.pos h.small (le_of_not_gt (fun ha=>hm.not_gt ((h.score v).mp ha))) (v.change.equilibrium h.fix)
  · rw [v.ordinate];exact div_pos h.level v.hr
  rw [v.trace,h.rate];exact div_pos ht (h.time_pos v)

theorem alone (ht : tr w.f w.q^2<4*det w.f w.q) (hs : tr w.f w.s≤0) : Alone p.c.field p.center := by
  unfold c;rw [←Tests.spec]
  intro x hz hy hx
  have he := p.frame h.root
  obtain ⟨v,rfl⟩ := surj_frame he x
  rw [field_eval] at hz
  rw [field_trace,(he.eigenvalues _).1] at hx
  rcases h.root.every_zero ((frame_zeros he _).mp hz) with rfl|rfl|rfl|rfl
  · exact ((exclusive h.root ht).2.1.not_gt hx).elim
  · rfl
  · have hh := (p.ordered h.root h.hp h.hd).2.2.2.2
    have ha : (p.map w.r).2=p.Y (-w.v) := by rw [w.mark];simp [Y,neg_div]
    exact (hh.not_gt (hy.trans_eq ha)).elim
  exact (hs.not_gt hx).elim

theorem opposite (ht : 0≤tr w.f w.q) (hf : tr w.f w.q^2<4*det w.f w.q)
    (hm : w.m<0) (hs : tr w.f w.s≤0) : Fence.Strict (field w.f) w.q := by
  apply h.pulls
  by_cases hv : p.c.HasOrbit p.center
  swap;exact fun _ hs _ _ hr=> (hv ⟨_,hr.1,hs⟩).elim
  obtain ⟨v⟩ := h.roots hv
  apply Fence.Strict.pull v.change (inv_pos.mpr (h.time_pos v)) (both_smooth v)
  apply middle_strict (h.reg v) h.pos h.small ((h.score v).mpr hm) (v.change.equilibrium h.fix)
  · rw [v.ordinate];exact div_pos h.level v.hr
  · rw [v.trace,h.rate];exact div_nonneg ht (h.time_pos v).le
  intro n he hn ht
  obtain ⟨z,rfl⟩ := v.change.map.surjective n
  have hu := v.change.symm.equilibrium he
  change p.c.field.eval (v.change.map.symm (v.change.map z))=0 at hu
  rw [Homeomorph.symm_apply_apply] at hu
  rw [v.ordinate,div_pos_iff_of_pos_right v.hr] at hn
  rw [v.trace,div_pos_iff_of_pos_right (h.time_pos v)] at ht
  rw [h.alone hf hs z hu hn ht]

theorem stable (ht : 0<tr w.f w.q) : Sct.Stable (field w.f) w.q := by
  rcases lt_or_ge w.m 0 with hm|hm
  swap;exact fun _=>(h.contracts ht hm).clean
  have hs : Sct.Stable p.c.field p.center := by
    by_cases hv : p.c.HasOrbit p.center
    swap;exact fun _ _ hs _ _ hr _=>hv ⟨_,hr.1,hs⟩
    obtain ⟨v⟩ := h.roots hv
    apply Sct.Stable.both v
    have h₁ : 0<(v.change.map p.center).2 := by rw [v.ordinate];exact div_pos h.level v.hr
    have h₂ : 0<v.params.field.trace (v.change.map p.center) := by rw [v.trace,h.rate];exact div_pos ht (h.time_pos v)
    exact Sct.Damp.mid_clean (h.reg v) h.pos h.small ((h.score v).mpr hm) (v.change.equilibrium h.fix) h₁ h₂.ne'
  unfold c at hs;rw [←Tests.spec] at hs
  apply Sct.Stable.pull (H:=field p.raw.make) (A:=p.M) (u:=p.off) _ hs
  simp only [Perturb.coefficients_field];exact p.frame h.root
end Chambers.Skies.Median.Pole.Usable