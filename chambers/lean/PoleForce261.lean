import PivotPoles261

/-! A forcing with strict constant sign is incompatible with a
connection that leaves a normally contracting line and returns to
a normally expanding line. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Barrier

variable {u a b : ℝ → ℝ}

private theorem starts_positive (hd : ∀ t, HasDerivAt u (a t*u t+b t) t)
    (hn : ∀ t, 0 < b t) (hy : Tendsto u atBot (𝓝 0))
    (ha : ∀ᶠ t in atBot, a t < 0) (t : ℝ) : 0 < u t := by
  by_contra! he
  have hh (s : ℝ) (hs : s < t) : u s < 0 := by
    by_contra! h
    apply he.not_gt
    apply FourCycles.Excursion.upcross hs (fun x _ => (hd x).differentiableAt) _ h
    intro x _ hx
    rw [(hd x).deriv,hx,mul_zero,zero_add]
    exact hn x
  obtain ⟨s,hs⟩ := eventually_atBot.mp (ha.and (eventually_lt_atBot t))
  have hmono : StrictMonoOn u (Iic s) := by
    apply strictMonoOn_of_deriv_pos (convex_Iic _)
      (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt).continuousOn
    intro x hx
    obtain ⟨h,h'⟩ := hs _ (show x ∈ Iic s from interior_subset hx)
    rw [(hd x).deriv]
    exact add_pos (mul_pos_of_neg_of_neg h (hh x h')) (hn x)
  have he := le_of_tendsto hy ((eventually_lt_atBot s).mono fun x hx =>
    (hmono (show x ≤ s from hx.le) (show s ≤ s from le_rfl) hx).le)
  exact (hh s (hs s le_rfl).2).not_ge he

theorem vanishing_force {c : ℝ} (hc : Continuous a)
    (hd : ∀ t, HasDerivAt u (a t*u t+c*b t) t)
    (hb : ∀ t, 0 < b t) (hl : Tendsto u atBot (𝓝 0)) (hr : Tendsto u atTop (𝓝 0))
    {r s : ℝ} (ha : Tendsto a atBot (𝓝 r)) (ha' : Tendsto a atTop (𝓝 s))
    (h₁ : r < 0) (h₂ : 0 < s) : c = 0 ∧ ∀ t, u t = 0 := by
  have he : c = 0 := by
    by_contra hn
    have hh (t : ℝ) : HasDerivAt (fun t => c*u t) (a t*(c*u t)+c^2*b t) t :=
      ((hd t).const_mul c).congr_deriv (by ring)
    have hm (t : ℝ) : 0 < c*u t := starts_positive hh
      (fun t => mul_pos (sq_pos_of_ne_zero hn) (hb t)) (by simpa using hl.const_mul c)
      (ha.eventually (eventually_lt_nhds h₁)) t
    let U := fun t => -(c*u (-t))
    have hder (t : ℝ) : HasDerivAt U ((-a (-t))*U t+c^2*b (-t)) t :=
      (((hh (-t)).comp t (hasDerivAt_neg t)).neg).congr_deriv (by unfold U; ring)
    have hv := starts_positive hder (fun t => mul_pos (sq_pos_of_ne_zero hn) (hb (-t)))
      (show Tendsto U atBot (𝓝 0) by simpa [U] using ((hr.comp tendsto_neg_atBot_atTop).const_mul c).neg)
      (show ∀ᶠ t in atBot, -a (-t) < 0 from
        (ha'.comp tendsto_neg_atBot_atTop).neg.eventually (eventually_lt_nhds (neg_neg_of_pos h₂))) 0
    exact (hm (-0)).not_gt (neg_pos.mp hv)
  refine ⟨he,?_⟩
  simp only [he,zero_mul,add_zero] at hd
  intro t
  by_contra hn
  apply h₁.not_ge
  apply goes_left hd hl ha
  intro x hx
  have hi := linear_constant hc hd t x
  rw [hx,mul_zero] at hi
  exact mul_ne_zero (scale_pos a t).ne' hn hi

end Chambers.Barrier