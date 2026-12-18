import HopfLocal261

/-! Pairing opposite signed roots by the analytic half crossing. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace FourCycles.Confinement.Hopf
variable {F : Field} {a : Plane} (H : Signed F a) (h : ZeroTrace F a)

def negativeRay (a : Plane) := launch a '' Iio 0

theorem scale_negative {r : ℝ} (hr : r < 0) (he : F.eval a = 0)
    (h : (zoom F a r).FirstHit Rotation.ray (1,0) (1,0)) :
    F.FirstHit (negativeRay a) (launch a r) (launch a r) := by
  obtain ⟨T,hT,z,h₀,h₁,hder,hno⟩ := h
  refine ⟨T,hT,fun t => a + r • z t,by simp [h₀,launch],by simp [h₁,launch],
    fun t ht => zoom_ode he (hder t ht),?_⟩
  rintro t ht ⟨u,hu,heq⟩
  have hx : u = r*(z t).1 := by simpa [launch] using congrArg Prod.fst heq
  have hy : 0 = r*(z t).2 := by simpa [launch] using congrArg Prod.snd heq
  apply hno t ht
  exact ⟨pos_of_mul_neg_right (hx ▸ hu) hr.le,(mul_eq_zero.mp hy.symm).resolve_left hr.ne⟩

theorem neg_unique : ∀ᶠ w in 𝓝 (origin F a), (Flow.field w.1.1).eval w.1.2 = 0 →
    w.2 < 0 → Signed.gap H w = 0 → ∀ Γ, (Flow.field w.1.1).PeriodicOrbit Γ →
      launch w.1.2 w.2 ∈ Γ → Γ ∩ negativeRay w.1.2 = {launch w.1.2 w.2} := by
  have hh := H.first
  rw [←Signed.init] at hh
  filter_upwards [start_smooth.continuous.continuousAt.eventually hh] with w hw he hr hg Γ hΓ hx
  obtain ⟨⟨_,hy⟩,hw⟩ := hw ⟨zero_lt_one,rfl⟩
  change (zoom (Flow.field w.1.1) w.1.2 w.2).FirstHit Rotation.ray (1,0) (Signed.endOf H w) at hw
  rw [show Signed.endOf H w=(1,0) from Prod.ext (sub_eq_zero.mp hg) hy] at hw
  obtain ⟨G,hG,hi⟩ := (scale_negative hr he hw).periodic ⟨w.2,hr,rfl⟩
  rw [hΓ.eq_of_mem hG hx ((hi.symm.subset (mem_singleton _)).1)]
  exact hi

structure Half (H : Signed F a) where
  crossing : Flow.Data × ℝ → ℝ
  analytic : AnalyticAt ℝ crossing (origin F a)
  eqn : crossing (origin F a) = turnTime F a / 2
  hit : ∀ᶠ w in 𝓝 (origin F a), (Signed.path H w (crossing w)).2 = 0

include h in
theorem build_half : Nonempty (Half H) := by
  let w := origin F a
  let T := turnTime F a / 2
  have hT : T ∈ Ioo 0 (turnTime F a) := ⟨half_pos h.Tpos,half_lt_self h.Tpos⟩
  have hI : T ∈ Ioo (-H.δ) (turnTime F a+H.δ) := ⟨by linarith [hT.1,H.pos],by linarith [hT.2,H.pos]⟩
  let P := fun v : (Flow.Data × ℝ) × ℝ => (Signed.path H v.1 v.2).2
  have hc : ContDiffAt ℝ ω P (w,T) :=
    (analyticAt_snd.comp (Signed.path_analytic H T hI)).contDiffAt
  have he : Signed.path H w T = (-1,0) := by
    rw [Signed.base H (Ioo_subset_Icc_self hT),h.half]; simp
  have hv : fderiv ℝ P (w,T) (0,1) ≠ 0 := by
    have hh := (hc.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt T
      ((hasDerivAt_const T w).prodMk (hasDerivAt_id T))
    have ho := (mem_of_mem_nhds (Signed.nearby H h)).2.2.2.2
    rw [Signed.time_base] at ho
    have hd := (ho _ (Ioo_subset_Icc_self hT)).snd
    rw [hh.unique hd,he]
    simpa [w,origin,zoom_zero,Retention.jac] using h.ynz
  have hi : ((fderiv ℝ P (w,T)).comp (ContinuousLinearMap.inr ℝ (Flow.Data × ℝ) ℝ)).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hv),?_⟩
    ext
    simp
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  refine ⟨⟨hc.implicitFunction hn hi,(hc.contDiffAt_implicitFunction hn hi).analyticAt,
    hc.implicitFunction_apply_self hn hi,?_⟩⟩
  filter_upwards [hc.eventually_apply_implicitFunction hn hi] with v hv
  exact hv.trans (congrArg Prod.snd he)

namespace Half
variable {H} (B : Half H)

def factor (w : Flow.Data × ℝ) := (Signed.path H w (B.crossing w)).1

def partner (w : Flow.Data × ℝ) := w.2 * B.factor w

include h in
theorem smooth : AnalyticAt ℝ B.factor (origin F a) := by
  have ht : B.crossing (origin F a) ∈ Ioo (-H.δ) (turnTime F a+H.δ) := by
    rw [B.eqn]; constructor <;> linarith [H.pos,h.Tpos]
  exact analyticAt_fst.comp ((Signed.path_analytic H _ ht).comp
    (f:=fun w => (w,B.crossing w)) (analyticAt_id.prod B.analytic))

include h in
theorem start : B.factor (origin F a) = -1 := by
  rw [factor,B.eqn,Signed.base H ⟨(half_pos h.Tpos).le,(half_lt_self h.Tpos).le⟩,h.half]
  simp

include h in
theorem partner_smooth : AnalyticAt ℝ B.partner (origin F a) := analyticAt_snd.mul (B.smooth h)

include h in
theorem falling : ∀ᶠ w in 𝓝 (origin F a), deriv (fun r => B.partner (w.1,r)) w.2 < 0 := by
  have hf := B.partner_smooth h
  have hd : ContDiffAt ℝ 1 B.partner (origin F a) := hf.contDiffAt
  have hh : ContinuousAt (fun w => fderiv ℝ B.partner w (0,1)) (origin F a) :=
    (hd.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have he (d : Flow.Data) (x : ℝ) (he : DifferentiableAt ℝ B.partner (d,x)) :
      deriv (fun r => B.partner (d,r)) x = fderiv ℝ B.partner (d,x) (0,1) :=
    (he.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x d).prodMk (hasDerivAt_id x))).deriv
  have hp : fderiv ℝ B.partner (origin F a) (0,1) < 0 := by
    let d := (Flow.coefficients F,a)
    have hr : DifferentiableAt ℝ (fun t : ℝ => B.factor (d,t)) 0 := by
      have hm : AnalyticAt ℝ B.factor (d,0) := B.smooth h
      exact (hm.comp (f:=fun r : ℝ => (d,r)) (analyticAt_const.prod analyticAt_id)).differentiableAt
    have ht := (hasDerivAt_id' (0:ℝ)).fun_mul hr.hasDerivAt
    change fderiv ℝ B.partner (d,0) (0,1) < 0
    rw [←he d 0 hf.differentiableAt]
    change deriv (fun t => t * B.factor (d,t)) 0 < 0
    rw [ht.deriv,show B.factor (d,0) = -1 from B.start h]
    norm_num
  filter_upwards [hf.eventually_analyticAt,hh.eventually_lt_const hp] with w hw hk
  rw [he _ _ hw.differentiableAt]
  exact hk

end Half
end FourCycles.Confinement.Hopf
