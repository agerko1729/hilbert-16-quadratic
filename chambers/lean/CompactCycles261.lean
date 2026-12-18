import PeriodBound261

/-! Compactness of periodic images at coefficients without a
nonhyperbolic equilibrium or a circuit. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers

theorem Trajectory.period_of_hit {f : Coeff} {x : ℝ → Space} (h : Trajectory f x)
    {a b : ℝ} (he : x b = x a) : Periodic x (b-a) :=
  congrFun ((h.shift _).unique h (s:=a) (by simpa using he))

theorem Trajectory.first_period {f : Coeff} {x : ℝ → Space} (h : Trajectory f x)
    {P : ℝ} (hP : 0 < P) (he : x P = x 0) : ∃ T, ClosedOrbit f x T := by
  have hh := (h.ode 0).eventually_ne (c:=x 0) (h.moving 0)
  obtain ⟨u,hu,hv⟩ := (nhdsGT_basis 0).eventually_iff.mp (hh.filter_mono (nhdsGT_le_nhdsNE 0))
  have hul : u ≤ P := le_of_not_gt fun h => hv ⟨hP,h⟩ he
  let S := Icc u P ∩ {t | x t = x 0}
  have hc : IsCompact S := isCompact_Icc.inter_right (isClosed_eq h.cont continuous_const)
  obtain ⟨T,⟨⟨h₁,h₂⟩,he⟩,hmin⟩ := hc.exists_isLeast ⟨P,⟨hul,le_rfl⟩,he⟩
  have nohit (t : ℝ) (ht : t ∈ Ioo 0 T) (he : x t = x 0) : False := by
    rcases lt_or_ge t u with h'|h'
    · exact hv ⟨ht.1,h'⟩ he
    · exact ht.2.not_ge (hmin ⟨⟨h',ht.2.le.trans h₂⟩,he⟩)
  refine ⟨T,h,hu.trans_le h₁,by simpa using h.period_of_hit he,?_⟩
  intro a ha b hb hab
  rcases lt_trichotomy a b with h'|h'|h'
  · exact (nohit (b-a) ⟨sub_pos.mpr h',by linarith [ha.1,hb.2]⟩
      (by simpa using h.period_of_hit hab.symm 0)).elim
  · exact h'
  · exact (nohit (a-b) ⟨sub_pos.mpr h',by linarith [hb.1,ha.2]⟩
      (by simpa using h.period_of_hit hab 0)).elim

namespace Limit
variable {ι : Type*} {l : Ultrafilter ι} {f : Coeff} {F : ι → Coeff} {T : ι → ℝ}
  {z : ι → ℝ → Space} {x : ℝ → Space}

theorem inside {D : ℝ} (hf : Tendsto F l (𝓝 f))
    (hz : ∀ᶠ n in (l:Filter ι), ClosedOrbit (F n) (z n) (T n)) (hd : ∀ᶠ n in (l:Filter ι), T n ≤ D)
    (hx : ∀ t, Tendsto (fun n => z n t) l (𝓝 (x t)))
    {S : Set Space} (hS : ∀ t, S ∈ 𝓝 (x t)) : ∀ᶠ n in (l:Filter ι), range (z n) ⊆ S := by
  by_contra hn
  have hb : ∀ᶠ n in (l:Filter ι), ∃ t ∈ Icc 0 D, z n t ∉ S := by
    filter_upwards [hz,hd,Ultrafilter.eventually_not.mpr hn] with n hn' hd' he
    obtain ⟨q,⟨r,rfl⟩,hr⟩ := not_subset.mp he
    obtain ⟨t,ht,h⟩ := hn'.periodic.exists_mem_Ico hn'.pos r 0
    exact ⟨t,⟨ht.1,by linarith [ht.2]⟩,h ▸ hr⟩
  obtain ⟨b,hb⟩ := hb.choice
  obtain ⟨t,ht,ht'⟩ := isCompact_Icc.ultrafilter_le_nhds' (l.map b) (hb.mono fun _ h => h.1)
  have hs := Solution.moving_time (hz.mono fun _ h => h.toTrajectory.solution) hf
    (show Tendsto b l (𝓝 t) from ht') (hx t)
  obtain ⟨n,hn,he⟩ := (hb.and (hs.eventually (hS t))).exists
  exact hn.2 he

theorem not_stationary_local {D : ℝ} (hc : compact f (x 0) = 0 → Nonempty (Local.Coordinates f (x 0)))
    (hf : Tendsto F l (𝓝 f)) (hz : ∀ᶠ n in (l:Filter ι), ClosedOrbit (F n) (z n) (T n))
    (hd : ∀ᶠ n in (l:Filter ι), T n ≤ D) (hx : Solution f x)
    (hx' : ∀ t, Tendsto (fun n => z n t) l (𝓝 (x t))) : Trajectory f x := by
  apply hx.trajectory (s:=0)
  intro he
  obtain ⟨C⟩ := hc he
  obtain ⟨r,hr,h⟩ := Local.no_small C
  have hs (t : ℝ) : Metric.ball (x 0) r ∈ 𝓝 (x t) := by
    rw [congrFun (hx.const_of_zero he) t]
    exact Metric.ball_mem_nhds _ hr
  obtain ⟨n,hn,he,he'⟩ := (hz.and ((hf.eventually h).and (inside hf hz hd hx' hs))).exists
  obtain ⟨t,ht⟩ := he _ _ hn
  exact ht.not_gt (he' ⟨t,rfl⟩)

theorem not_stationary {D : ℝ} (h₁ : ¬badFinite f) (h₂ : ¬badInfinity f)
    (hf : Tendsto F l (𝓝 f)) (hz : ∀ᶠ n in (l:Filter ι), ClosedOrbit (F n) (z n) (T n))
    (hd : ∀ᶠ n in (l:Filter ι), T n ≤ D) (hx : Solution f x)
    (hx' : ∀ t, Tendsto (fun n => z n t) l (𝓝 (x t))) : Trajectory f x := by
  exact not_stationary_local (fun he => Local.coordinates h₁ h₂ ⟨hx.mem 0,he⟩) hf hz hd hx hx'

theorem closed_of_limit {D : ℝ} (hf : Tendsto F l (𝓝 f))
    (hz : ∀ᶠ n in (l:Filter ι), ClosedOrbit (F n) (z n) (T n))
    (hb : ∀ᶠ n in (l:Filter ι), T n ∈ Icc 0 D) (hm : Trajectory f x)
    (hx' : ∀ t, Tendsto (fun n => z n t) l (𝓝 (x t))) : ∃ P, ClosedOrbit f x P := by
  have hs := hz.mono (fun _ h => h.toTrajectory.solution)
  obtain ⟨U,hU,ht⟩ := isCompact_Icc.ultrafilter_le_nhds' (l.map T) hb
  change Tendsto T l (𝓝 U) at ht
  have hpos : 0 < U := by
    rcases hU.1.eq_or_lt with he|h
    · rw [← he] at ht
      have hconst : x = fun _ => x 0 := by
        funext t
        obtain ⟨a,ha⟩ := (hz.mono (fun _ h => h.periodic.exists_mem_Ico h.pos t 0)).choice
        have hh : Tendsto a l (𝓝 0) := squeeze_zero'
          (ha.mono fun _ h => h.1.1) (ha.mono fun _ h => by simpa using h.1.2.le) ht
        exact tendsto_nhds_unique ((hx' t).congr' (ha.mono fun _ h => h.2))
          (Solution.moving_time hs hf hh (hx' 0))
      have hder := hm.ode 0
      rw [hconst] at hder
      exact (hm.moving 0 (hder.unique (hasDerivAt_const 0 _))).elim
    · exact h
  have he : x U = x 0 := by
    apply tendsto_nhds_unique (Solution.moving_time hs hf ht (hx' U))
    exact (hx' 0).congr' (hz.mono fun _ h => by simpa using (h.periodic 0).symm)
  exact hm.first_period hpos he

theorem compact_cycles (h₁ : ¬badFinite f) (h₂ : ¬badInfinity f) (hc : ¬circuit f)
    (hf : Tendsto F l (𝓝 f)) (hz : ∀ᶠ n in (l:Filter ι), ClosedOrbit (F n) (z n) (T n)) :
    ∃ x P, ClosedOrbit f x P ∧ ∀ t, Tendsto (fun n => z n t) l (𝓝 (x t)) := by
  obtain ⟨D,hd⟩ := local_period_bound h₁ h₂ hc
  have hb : ∀ᶠ n in (l:Filter ι), T n ∈ Icc 0 D := by
    filter_upwards [hz,hf.eventually hd] with n h h' using ⟨h.pos.le,(h' _ _ h).le⟩
  have hs := hz.mono (fun _ h => h.toTrajectory.solution)
  obtain ⟨x,hx,hx'⟩ := Solution.extract hs hf
  have hm := not_stationary h₁ h₂ hf hz (hb.mono fun _ h => h.2) hx hx'
  obtain ⟨P,hP⟩ := closed_of_limit hf hz hb hm hx'
  exact ⟨x,P,hP,hx'⟩

theorem capture (h₁ : ¬badFinite f) (h₂ : ¬badInfinity f) (hc : ¬circuit f)
    {S : Set Space} (hS : ∀ z T, ClosedOrbit f z T → ∃ t, S ∈ 𝓝 (z t)) :
    ∀ᶠ g in 𝓝 f, ∀ z T, ClosedOrbit g z T → ∃ t, z t ∈ S := by
  apply Filter.mem_iff_ultrafilter.mpr
  intro l hl
  by_contra hn
  change ¬ ∀ᶠ g in (l:Filter Coeff), ∀ z T, ClosedOrbit g z T → ∃ t, z t ∈ S at hn
  have hh := Ultrafilter.eventually_not.mpr hn
  push Not at hh
  obtain ⟨z,hz⟩ := hh.choice
  obtain ⟨T,hT⟩ := hz.choice
  obtain ⟨x,P,hP,hp⟩ := compact_cycles h₁ h₂ hc (tendsto_id.mono_left hl)
    (hT.mono fun _ h => h.1)
  obtain ⟨t,ht⟩ := hS _ _ hP
  obtain ⟨g,hg,hg'⟩ := (hT.and ((hp t).eventually ht)).exists
  exact hg.2 t hg'

end Limit
end Chambers
