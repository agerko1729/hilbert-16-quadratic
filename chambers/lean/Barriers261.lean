import Boundary261
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Scalar barriers and maxima for actual compactified trajectories. -/
open Filter Set
open scoped Topology
namespace Chambers.Barrier
noncomputable section

variable {u a b : ℝ → ℝ}

def scale (a : ℝ → ℝ) (t : ℝ) : ℝ := Real.exp (-(∫ s in 0..t, a s))

theorem scale_pos (a : ℝ → ℝ) (t : ℝ) : 0 < scale a t := Real.exp_pos _

theorem weighted_rate (ha : Continuous a) {t : ℝ} {q : ℝ}
    (hu : HasDerivAt u (a t * u t + q) t) :
    HasDerivAt (fun s => scale a s * u s) (scale a t * q) t := by
  have hr : HasDerivAt (scale a) (scale a t * (-a t)) t :=
    (ha.integral_hasStrictDerivAt 0 t).hasDerivAt.neg.exp
  exact (hr.mul hu).congr_deriv (by ring)

theorem linear_constant (ha : Continuous a) (hu : ∀ t, HasDerivAt u (a t * u t) t)
    (x y : ℝ) : scale a x * u x = scale a y * u y := by
  have hr (t : ℝ) : HasDerivAt (fun s => scale a s * u s) 0 t := by
    simpa only [mul_zero] using weighted_rate (q:=0) ha ((hu t).congr_deriv (add_zero _).symm)
  exact is_const_of_deriv_eq_zero (fun t => (hr t).differentiableAt) (fun t => (hr t).deriv) x y

theorem stays_interior {f : Coeff} {z : ℝ → Space}
    (h : Trajectory f z) (h₀ : ∃ t, 0 < (z t).2) (t : ℝ) : 0 < (z t).2 := by
  obtain ⟨s,hs⟩ := h₀
  have hc : Continuous z := continuous_iff_continuousAt.mpr fun t => (h.ode t).continuousAt
  let a := fun t => -(radial f (z t))
  have ha : Continuous a := by unfold a radial hom; fun_prop
  have hu (t) : HasDerivAt (fun v => (z v).2) (a t * (z t).2) t := h.W t
  have hp := mul_pos (scale_pos a s) hs
  rw [linear_constant ha hu s t] at hp
  exact (mul_pos_iff_of_pos_left (scale_pos a t)).mp hp

/-- Any positive value gives a positive local maximum for periodic or
homoclinic scalar data that vanish at the common limit. -/
def Ends (u : ℝ → ℝ) : Prop :=
  (∃ T > 0, Function.Periodic u T) ∨ (Tendsto u atBot (𝓝 0) ∧ Tendsto u atTop (𝓝 0))

theorem positive_max (he : Ends u) (hu : Continuous u) {t : ℝ} (ht : 0 < u t) :
    ∃ x, IsLocalMax u x ∧ 0 < u x := by
  rcases he with ⟨T,hT,hp⟩ | ⟨hl,hr⟩
  · obtain ⟨z,⟨x,rfl⟩,hx⟩ := (hp.compact_of_continuous hT.ne' hu).exists_isGreatest
      (range_nonempty u)
    exact ⟨x,Eventually.of_forall fun s => hx (mem_range_self s),ht.trans_le (hx (mem_range_self t))⟩
  obtain ⟨s,hs,hs'⟩ := ((eventually_lt_atBot t).and (hl.eventually (eventually_lt_nhds ht))).exists
  obtain ⟨r,hr,hr'⟩ := ((eventually_gt_atTop t).and (hr.eventually (eventually_lt_nhds ht))).exists
  have hm : t ∈ Icc s r := ⟨hs.le,hr.le⟩
  obtain ⟨x,hx,he⟩ := isCompact_Icc.exists_isMaxOn ⟨t,hm⟩ hu.continuousOn
  have he' : u t ≤ u x := he hm
  have hxs : s < x := lt_of_le_of_ne hx.1 (fun h => by subst x; linarith only [he',hs'])
  have hxr : x < r := lt_of_le_of_ne hx.2 (fun h => by subst x; linarith only [he',hr'])
  exact ⟨x,he.isLocalMax (Icc_mem_nhds hxs hxr),ht.trans_le he'⟩

theorem second_nonpos {t : ℝ} (hm : IsLocalMax u t) (hu : ContinuousAt u t) :
    deriv (deriv u) t ≤ 0 := by
  by_contra! h
  have hn := isLocalMin_of_deriv_deriv_pos h hm.deriv_eq_zero hu
  have he : u =ᶠ[𝓝 t] fun _ => u t := by
    filter_upwards [hm,hn] with y hy hz
    exact le_antisymm hy hz
  have h₀ : deriv (deriv u) t = 0 := by simpa using he.deriv.deriv_eq
  exact h.ne' h₀

theorem cannot_return (he : Ends (fun t => (u t)^2)) (hr : ∀ t, deriv u t ≠ 0) : False := by
  have hu : Differentiable ℝ u := fun t => differentiableAt_of_deriv_ne_zero (hr t)
  have hh : ∀ t, u t = 0 := by
    intro t
    by_contra h
    obtain ⟨x,hx,hp⟩ := positive_max he (hu.continuous.pow 2) (sq_pos_of_ne_zero h)
    have h₀ := hx.hasDerivAt_eq_zero ((hu x).hasDerivAt.pow 2)
    have he' : u x ≠ 0 := by intro he; simp [he] at hp
    simp [he',hr x] at h₀
  have he : u = fun _ => 0 := funext hh
  simpa [he] using hr 0

/-- A scalar that is strictly ordered or constant after multiplying
by a positive factor. -/
def Ordered (u : ℝ → ℝ) (v : ℝ) : Prop :=
  ∃ m : ℝ → ℝ, (∀ t, 0 < m t) ∧
    ((0 < v ∧ StrictMono (fun t => m t * u t)) ∨
     (v < 0 ∧ StrictAnti (fun t => m t * u t)) ∨
     (v = 0 ∧ ∀ t s, m t * u t = m s * u s))

theorem ordered_of_forcing {v : ℝ} (ha : Continuous a) (hb : ∀ t, 0 < b t)
    (hu : ∀ t, HasDerivAt u (a t * u t + v * b t) t) : Ordered u v := by
  refine ⟨scale a,scale_pos a,?_⟩
  rcases lt_trichotomy v 0 with h|h|h
  · refine .inr (.inl ⟨h,strictAnti_of_deriv_neg fun t => ?_⟩)
    rw [(weighted_rate ha (hu t)).deriv]
    exact mul_neg_of_pos_of_neg (scale_pos a t) (mul_neg_of_neg_of_pos h (hb t))
  · refine .inr (.inr ⟨h,linear_constant ha ?_⟩)
    simpa only [h,zero_mul,add_zero] using hu
  · refine .inl ⟨h,strictMono_of_deriv_pos fun t => ?_⟩
    rw [(weighted_rate ha (hu t)).deriv]
    exact mul_pos (scale_pos a t) (mul_pos h (hb t))

variable {v T x y : ℝ}

theorem Ordered.neg (h : Ordered u v) : Ordered (fun t => -u t) (-v) := by
  obtain ⟨m,hm,H⟩ := h
  refine ⟨m,hm,?_⟩
  rcases H with ⟨hv,h⟩|⟨hv,h⟩|⟨hv,h⟩
  · refine .inr (.inl ⟨neg_neg_of_pos hv,fun x y hh => ?_⟩)
    simpa using neg_lt_neg (h hh)
  · refine .inl ⟨neg_pos.mpr hv,fun x y hh => ?_⟩
    simpa using neg_lt_neg (h hh)
  · exact .inr (.inr ⟨by simp [hv], fun t s => by simp [h t s]⟩)

theorem Ordered.periodic (h : Ordered u v) (hu : Continuous u)
    (hp : Function.Periodic u T) (hT : 0 < T) :
    (∀ t, 0 < u t) ∨ (∀ t, u t < 0) ∨ (∀ t, u t = 0) := by
  by_cases he : ∃ t, u t = 0
  · obtain ⟨m,hm,H⟩ := h
    obtain ⟨t,ht⟩ := he
    have hh : t < t+T := lt_add_of_pos_right t hT
    rcases H with ⟨_,h⟩|⟨_,h⟩|⟨_,h⟩
    · have h1 := h hh
      simp [hp t,ht] at h1
    · have h1 := h hh
      simp [hp t,ht] at h1
    · right; right
      intro s
      simpa [ht,(hm s).ne'] using h s t
  by_cases h₀ : 0 < u 0
  · left; intro t
    by_contra! hn
    exact he (intermediate_value_univ t 0 hu ⟨hn,h₀.le⟩)
  · right; left; intro t
    by_contra! hn
    exact he (intermediate_value_univ 0 t hu ⟨le_of_not_gt h₀,hn⟩)

theorem Ordered.positive_ends (h : Ordered u v)
    (hl : Tendsto u atBot (𝓝 x)) (hr : Tendsto u atTop (𝓝 y))
    (hx : 0 < x) (hy : 0 < y) (t : ℝ) : 0 < u t := by
  obtain ⟨l,hlt,h₁⟩ := ((eventually_lt_atBot t).and (hl.eventually (eventually_gt_nhds hx))).exists
  obtain ⟨r,hrt,h₂⟩ := ((eventually_gt_atTop t).and (hr.eventually (eventually_gt_nhds hy))).exists
  obtain ⟨m,hm,h⟩ := h
  apply (mul_pos_iff_of_pos_left (hm t)).mp
  rcases h with ⟨_,hh⟩|⟨_,hh⟩|⟨_,hh⟩
  · exact (mul_pos (hm _) h₁).trans (hh hlt)
  · exact (mul_pos (hm _) h₂).trans (hh hrt)
  · rw [hh t l]
    exact mul_pos (hm _) h₁

theorem Ordered.opposite_ends (h : Ordered u v)
    (hl : Tendsto u atBot (𝓝 x)) (hr : Tendsto u atTop (𝓝 y))
    (hx : x < 0) (hy : 0 < y) : 0 < v := by
  obtain ⟨l,h₁⟩ := (hl.eventually (eventually_lt_nhds hx)).exists
  obtain ⟨r,hrl,h₂⟩ := ((eventually_gt_atTop l).and (hr.eventually (eventually_gt_nhds hy))).exists
  obtain ⟨m,hm,h⟩ := h
  have hlt : m l * u l < m r * u r :=
    (mul_neg_of_pos_of_neg (hm _) h₁).trans (mul_pos (hm _) h₂)
  rcases h with ⟨h,_⟩|⟨_,h⟩|⟨_,h⟩
  · exact h
  · exact (hlt.not_gt (h hrl)).elim
  · exact (hlt.ne (h _ _)).elim

end
end Chambers.Barrier
