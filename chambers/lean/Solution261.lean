import Physical261
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! Compactness for complete disk solutions, including stationary limits.
Using the same ultrafilter at every observation time avoids a diagonal
subsequence. The estimates also give convergence at varying times. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers

structure Solution (f : Coeff) (z : ℝ → Space) : Prop where
  mem : ∀ t, z t ∈ disk
  ode : ∀ t, HasDerivAt z (compact f (z t)) t

theorem Trajectory.solution {f : Coeff} {z : ℝ → Space} (h : Trajectory f z) :
    Solution f z := ⟨h.mem,h.ode⟩

namespace Solution
variable {f : Coeff} {x y : ℝ → Space}

theorem shift (h : Solution f x) (s : ℝ) : Solution f (fun t => x (t+s)) := by
  refine ⟨fun _ => h.mem _,fun t => ?_⟩
  have hh := (h.ode (t+s)).scomp t ((hasDerivAt_id' t).add_const s)
  rw [one_smul] at hh
  exact hh

theorem unique {s : ℝ} (hx : Solution f x) (hy : Solution f y) (he : x s = y s) : x = y := by
  have hf : ContDiff ℝ 1 (compact f) := by unfold compact radial hom; fun_prop
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    disk_compact hf.locallyLipschitz.locallyLipschitzOn
  exact ODE_solution_unique_univ (t₀:=s) (v:=fun _ => compact f)
    (s:=fun _ => disk) (fun _ => hK) (fun t => ⟨hx.ode t,hx.mem t⟩)
    (fun t => ⟨hy.ode t,hy.mem t⟩) he

theorem const_of_zero (hx : Solution f x) {s : ℝ} (he : compact f (x s) = 0) :
    x = fun _ => x s := by
  have h : Solution f (fun _ => x s) :=
    ⟨fun _ => hx.mem s,fun t => by rw [he]; exact hasDerivAt_const t _⟩
  exact hx.unique h (s:=s) rfl

theorem trajectory (hx : Solution f x) {s : ℝ} (he : compact f (x s) ≠ 0) :
    Trajectory f x := by
  refine ⟨hx.mem,hx.ode,fun t ht => ?_⟩
  exact he ((congrArg (compact f) (congrFun (hx.const_of_zero ht) s)).trans ht)

theorem compact_cont : Continuous (fun p : Coeff × Space => compact p.1 p.2) := by
  unfold compact radial hom
  fun_prop

theorem uniform_speed (f : Coeff) : ∃ C : NNReal, ∀ᶠ g in 𝓝 f,
    ∀ x, Solution g x → LipschitzWith C x := by
  have hc := (isCompact_closedBall f 1).prod disk_compact
  obtain ⟨C,hC⟩ := (hc.image compact_cont.nnnorm).bddAbove
  refine ⟨C,?_⟩
  filter_upwards [Metric.closedBall_mem_nhds _ zero_lt_one] with g hg x hx
  apply lipschitzWith_of_nnnorm_deriv_le (fun t => (hx.ode t).differentiableAt)
  intro t
  rw [(hx.ode t).deriv]
  exact hC ⟨(g,x t),⟨hg,hx.mem t⟩,rfl⟩

variable {ι : Type*} {l : Filter ι} {F : ι → Coeff} {z : ι → ℝ → Space}

theorem moving_time {s : ι → ℝ} {t : ℝ} {p : Space}
    (hz : ∀ᶠ n in l, Solution (F n) (z n)) (hf : Tendsto F l (𝓝 f))
    (hs : Tendsto s l (𝓝 t)) (ht : Tendsto (fun n => z n t) l (𝓝 p)) :
    Tendsto (fun n => z n (s n)) l (𝓝 p) := by
  obtain ⟨C,hC⟩ := uniform_speed f
  have h : Tendsto (fun n => (C:ℝ) * dist (s n) t + dist (z n t) p) l (𝓝 0) := by
    simpa using ((tendsto_iff_dist_tendsto_zero.mp hs).const_mul (C:ℝ)).add
      (tendsto_iff_dist_tendsto_zero.mp ht)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hz,hf.eventually hC,h.eventually (eventually_lt_nhds hε)] with n hn hc he
  exact (dist_triangle _ (z n t) _).trans_lt
    ((add_le_add_left ((hc _ hn).dist_le_mul _ _) _).trans_lt he)

theorem of_limit [NeBot l] (hz : ∀ᶠ n in l, Solution (F n) (z n)) (hf : Tendsto F l (𝓝 f))
    (hx : ∀ t, Tendsto (fun n => z n t) l (𝓝 (x t))) : Solution f x := by
  obtain ⟨C,hC⟩ := uniform_speed f
  have hl : LipschitzWith C x := by
    apply LipschitzWith.of_dist_le_mul
    intro t s
    apply le_of_tendsto ((hx t).dist (hx s))
    filter_upwards [hz,hf.eventually hC] with n hn hc using (hc _ hn).dist_le_mul t s
  refine ⟨fun t => disk_compact.isClosed.mem_of_tendsto (hx t) (hz.mono fun _ h => h.mem t),
    fun t => ?_⟩
  let u := l ×ˢ 𝓝 t
  have hs : Tendsto (Prod.snd : ι × ℝ → ℝ) u (𝓝 t) := tendsto_snd
  have hn : Tendsto (Prod.fst : ι × ℝ → ι) u l := tendsto_fst
  have hv := compact_cont.tendsto (f,x t)
  have hz' : Tendsto (fun n : ι × ℝ => z n.1 n.2) u (𝓝 (x t)) :=
    moving_time (hn.eventually hz) (hf.comp hn) hs ((hx t).comp hn)
  have h₁ := hv.comp ((hf.comp hn).prodMk_nhds hz')
  have h₂ := hv.comp (tendsto_const_nhds.prodMk_nhds ((hl.continuous.tendsto t).comp hs))
  refine hasDerivAt_of_tendstoUniformlyOnFilter (f:=z) (l:=l)
    (f':=fun n t => compact (F n) (z n t)) (g':=fun t => compact f (x t))
    ?_ ((hn.eventually hz).mono (fun n h => h.ode n.2)) (Eventually.of_forall hx)
  refine Metric.tendstoUniformlyOnFilter_iff.mpr (fun ε he => ?_)
  exact (h₂.dist h₁).eventually (eventually_lt_nhds (by simpa using he))

theorem extract {l : Ultrafilter ι} (hz : ∀ᶠ n in (l : Filter ι), Solution (F n) (z n))
    (hf : Tendsto F l (𝓝 f)) :
    ∃ x, Solution f x ∧ ∀ t, Tendsto (fun n => z n t) l (𝓝 (x t)) := by
  have hex (t : ℝ) : ∃ p, Tendsto (fun n => z n t) l (𝓝 p) := by
    obtain ⟨p,_,hp⟩ := disk_compact.ultrafilter_le_nhds' (l.map (fun n => z n t))
      (hz.mono fun _ h => h.mem t)
    exact ⟨p,hp⟩
  choose x hx using hex
  exact ⟨x,of_limit hz hf hx,hx⟩

end Solution
end Chambers
