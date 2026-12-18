import HalfReturn261

/-! At a positive root the crossing at the other end of the diameter
is a negative root. This uses a first-hit theorem on the negative ray,
without assuming that the diameter is a radial direction. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace FourCycles.Confinement.Hopf.Half
variable {F : Field} {a : Plane} {H : Signed F a} (B : Half H) (h : ZeroTrace F a)
include h

theorem same : ∀ᶠ w in 𝓝 (origin F a), (Flow.field w.1.1).eval w.1.2 = 0 →
    ∀ Γ, (Flow.field w.1.1).PeriodicOrbit Γ → launch w.1.2 w.2 ∈ Γ →
      launch w.1.2 (B.partner w) ∈ Γ := by
  have hc := B.analytic.continuousAt
  have hp : 0 < B.crossing (origin F a) := by rw [B.eqn]; exact half_pos h.Tpos
  have hq : B.crossing (origin F a) < Signed.timeOf H (origin F a) := by
    rw [B.eqn,Signed.time_base]; exact half_lt_self h.Tpos
  filter_upwards [hc.eventually_const_lt hp,hc.eventually_lt (Signed.time_analytic H).continuousAt hq,
    Signed.nearby H h,B.hit] with w hp hq hw heq he Γ hΓ hm
  obtain ⟨z,hz,hm',⟨T,hT,hper⟩,rfl⟩ := hΓ
  let L : Loop (Flow.field w.1.1) := ⟨z,hz,hm',T,hT,hper⟩
  let f := fun t => w.1.2 + w.2 • Signed.path H w t
  have hf : (Flow.field w.1.1).ArcODE f 0 (Signed.timeOf H w) :=
    fun t ht => zoom_ode he (hw.2.2.2.2 t ht)
  have hin : f 0 = launch w.1.2 w.2 := by simp [f,hw.2.2.2.1,launch]
  have hout : f (B.crossing w) = launch w.1.2 (B.partner w) := by
    ext <;> simp [f,partner,factor,heq]
  rw [←hout]
  exact (L.arc_iff hf ⟨hp.le,hq.le⟩).mpr (hin.symm ▸ hm)

theorem paired (hz : F.eval a = 0) : ∀ᶠ w in 𝓝 (origin F a),
    (Flow.field w.1.1).eval w.1.2 = 0 → 0 < w.2 →
    B.partner w < 0 ∧ (Signed.gap H w = 0 → Signed.gap H (w.1,B.partner w) = 0) := by
  obtain ⟨R,hR,hR'⟩ := enclosed h hz
  obtain ⟨Q,hQ,hQ'⟩ := two_sides H h
  obtain ⟨η,hη,hη'⟩ := prod_radius (neg_unique H)
  let ρ := min (min R Q) η
  have hρ : 0 < ρ := lt_min (lt_min hR hQ) hη
  have hrR : ρ ≤ R := (min_le_left _ _).trans (min_le_left _ _)
  have hrQ : ρ ≤ Q := (min_le_left _ _).trans (min_le_right _ _)
  have neg : B.factor (origin F a) < 0 := by rw [B.start h]; norm_num
  filter_upwards [(continuous_fst.tendsto (origin F a)).eventually (hR'.and (hQ'.and hη')),
    (B.smooth h).continuousAt.eventually_lt_const neg, B.same h,hasRay H h,Signed.physical H,
    track H h hρ] with w hw hn hs hr he ht h₀ hp
  have hneg : B.partner w < 0 := mul_neg_of_pos_of_neg hp hn
  refine ⟨hneg,fun hh => ?_⟩
  have hhit := he hp h₀
  rw [hh,mul_zero,sub_eq_zero] at hhit
  obtain ⟨Γ,hG,hΓ⟩ := (hr h₀ hp).orbit h₀ hhit
  have hm := (hG.symm.subset (mem_singleton _)).1
  have hb := (ht h₀ _ hΓ.periodic hm).2 ((root_iff H w.1 hp.ne').1 hh)
  have hsur := hw.1 h₀ _ hΓ.periodic (hb.trans (Metric.ball_subset_ball hrR))
  obtain ⟨x,_,hx,_,hmx,_,hv,_⟩ :=
    hw.2.1 h₀ _ hΓ.periodic hsur (hb.trans (Metric.ball_subset_ball hrQ))
  have he := hb hmx
  rw [Metric.mem_ball,launch_dist] at he
  have huniq := hw.2.2 x (he.trans_le (min_le_right _ _)) h₀ hx hv _ hΓ.periodic hmx
  have heq : launch w.1.2 (B.partner w) = launch w.1.2 x :=
    huniq.subset ⟨hs h₀ _ hΓ.periodic hm,_,hneg,rfl⟩
  rw [launch_injective w.1.2 heq]
  exact hv

theorem descending : ∃ r > (0:ℝ), ∀ᶠ d in 𝓝 (Flow.coefficients F,a),
    StrictAntiOn (fun x => B.partner (d,x)) (Ioo 0 r) := by
  obtain ⟨r,hr,hk⟩ := prod_radius (B.falling h)
  refine ⟨r,hr,?_⟩
  filter_upwards [hk] with d hd
  have hv (x : ℝ) (hx : x ∈ Ioo 0 r) := hd x (by simpa [abs_of_pos hx.1] using hx.2)
  exact strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    (fun x hx => (differentiableAt_of_deriv_ne_zero (hv x hx).ne).continuousAt.continuousWithinAt)
    (fun x hx => hv x (interior_subset hx))

end FourCycles.Confinement.Hopf.Half
