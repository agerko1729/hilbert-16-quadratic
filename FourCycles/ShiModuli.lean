module

public import FourCycles.ShiFamily
public import FourCycles.TwoFocusLocal
public import FourCycles.ShiMaximal

@[expose] public section

/-! # Five independent parameters at the Shi maximizer -/

namespace FourCycles.Shi
open Set Filter TwoFocus
open scoped Topology

/-- No distant representative is needed. The parameters can be confined
to any prescribed neighborhood of the base vector by shrinking the
coefficient neighborhood. -/
theorem maximal_chart {V : Set TwoFocus.Params} (hv : V ∈ 𝓝 base) :
    ∀ᶠ c in 𝓝 (Flow.coefficients field), (Flow.field c).cycles.encard = 4 ∧
      ThreeOne (Flow.field c) ∧ ∃! p, p ∈ V ∧ Represents (Flow.field c) p := by
  have h := regular_base.distinguished
  rw [form_base] at h
  have hm : canonical (Flow.field (Flow.coefficients field)) = base := canonical_form regular_base
  filter_upwards [maximal_near,h.near,h.continuousAt.eventually_mem (hm.symm ▸ hv)]
    with c hc he hp
  exact ⟨hc.1,hc.2,_,⟨hp,he⟩,fun _ hq => hq.2.unique he⟩

/-- Different points of the ball remain distinct under the repository's
affine conjugacies, including those that reverse time. -/
theorem maximal_family :
    ∃ r > (0:ℝ),
      (∀ p ∈ Metric.ball base r,
        Regular p ∧ (TwoFocus.form p).cycles.encard = 4 ∧ ThreeOne (TwoFocus.form p)) ∧
      (∀ p ∈ Metric.ball base r, ∀ q ∈ Metric.ball base r,
        ∀ e : Conjugacy (TwoFocus.form p) (TwoFocus.form q), e.AffineRep → p = q) ∧
      ∀ᶠ c in 𝓝 (Flow.coefficients field),
        ∃! p, p ∈ Metric.ball base r ∧ Represents (Flow.field c) p := by
  obtain ⟨r,hr,h⟩ := family_ball
  have near := maximal_chart (Metric.ball_mem_nhds base hr)
  refine ⟨r,hr,?_,fun p hp q hq _ he => affine_rigid (h p hp).1 (h q hq).1 he,
    near.mono (fun _ hc => hc.2.2)⟩
  intro p hp
  obtain ⟨_,hu,hd⟩ := theorem_1_1 (TwoFocus.form p)
  have he := le_antisymm hu (h p hp).2
  exact ⟨(h p hp).1,he,hd he⟩

end FourCycles.Shi
