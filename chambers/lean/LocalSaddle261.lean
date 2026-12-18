import LocalForm261

/-! No small nearby periodic orbits. A zero with incoming and
outgoing regular orbits must be a saddle. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Local
variable {f : Coeff} {p : Space}

theorem no_small (C : Coordinates f p) : ∃ r : ℝ, 0 < r ∧ ∀ᶠ g in 𝓝 f,
    ∀ z T, ClosedOrbit g z T → ∃ t, r ≤ dist (z t) p := by
  obtain ⟨N,hN,S,hS,h⟩ := C.near
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp hS
  refine ⟨r,hr,?_⟩
  filter_upwards [hN] with g hg z T hz
  by_contra! hn
  exact hz.no_increase (C.Q g) (strictMono_of_deriv_pos
    (fun t => h g hg z hz.toTrajectory t (he (hn t))))

theorem negative_at_end {u : ℝ → ℝ} (hd : ∀ᶠ t in atTop, 0 < deriv u t)
    (hu : Continuous u) (ht : Tendsto u atTop (𝓝 0)) : ∃ t, u t < 0 := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 hd
  have h := strictMonoOn_of_deriv_pos (convex_Ici a) hu.continuousOn
    (fun t h => ha t (interior_subset h))
  have he : u a < u (a+1) := h (by simp) (by simp) (lt_add_one a)
  have he' : u (a+1) ≤ 0 := ge_of_tendsto ht ((eventually_gt_atTop _).mono
    (fun t ht => (h (by simp) (le_trans (le_add_of_nonneg_right zero_le_one) ht.le) ht).le))
  exact ⟨a,he.trans_le he'⟩

theorem positive_at_start {u : ℝ → ℝ} (hd : ∀ᶠ t in atBot, 0 < deriv u t)
    (hu : Continuous u) (ht : Tendsto u atBot (𝓝 0)) : ∃ t, 0 < u t := by
  obtain ⟨a,ha⟩ := eventually_atBot.1 hd
  have h := strictMonoOn_of_deriv_pos (convex_Iic a) hu.continuousOn
    (fun t h => ha t (mem_Iic.mp (interior_subset h)))
  have he : u (a-1) < u a := h (by simp) (by simp) (sub_one_lt a)
  have he' : 0 ≤ u (a-1) := le_of_tendsto ht ((eventually_lt_atBot _).mono
    (fun t ht => (h (le_trans ht.le (sub_le_self _ zero_le_one)) (by simp) ht).le))
  exact ⟨a,he'.trans_lt he⟩

theorem saddle_of_both (C : Coordinates f p) (hz : compact f p = 0)
    {x y : ℝ → Space} (hx : Trajectory f x) (hy : Trajectory f y)
    (hx' : Tendsto x atTop (𝓝 p)) (hy' : Tendsto y atBot (𝓝 p)) : saddle f p := by
  apply C.sign
  by_contra! hn
  obtain ⟨N,hN,S,hS,h⟩ := C.near
  have hp := h _ (mem_of_mem_nhds hN)
  have he : Tendsto (C.Q f) (𝓝 p) (𝓝 0) := by
    rw [← C.zero hz]
    exact (C.Q_cont f).tendsto p
  rcases C.A.weak_sign hn with hc|hc
  · obtain ⟨t,ht⟩ := negative_at_end ((hx'.eventually hS).mono (hp x hx))
      ((C.Q_cont f).comp hx.cont) (he.comp hx')
    exact ht.not_ge (hc _)
  · obtain ⟨t,ht⟩ := positive_at_start ((hy'.eventually hS).mono (hp y hy))
      ((C.Q_cont f).comp hy.cont) (he.comp hy')
    exact ht.not_ge (hc _)

end Chambers.Local
