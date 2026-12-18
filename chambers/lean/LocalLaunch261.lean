import FourCycles.WeakReverse
import FourCycles.CycleIsolation

/-! The physical signed-radius map near a weak focus. No radial
direction is imposed on the homogeneous quadratic part. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace FourCycles.Confinement.Hopf
variable {F : Field} {a : Plane} (H : Signed F a) (h : ZeroTrace F a)

def advance (w : Flow.Data × ℝ) := w.2 * (Signed.endOf H w).1

include h in
theorem monotonic : ∀ᶠ w in 𝓝 (origin F a), 0 < deriv (fun x => advance H (w.1,x)) w.2 := by
  have hf : AnalyticAt ℝ (advance H) (origin F a) :=
    analyticAt_snd.mul (analyticAt_fst.comp (Signed.end_analytic H))
  have hd : ContDiffAt ℝ 1 (advance H) (origin F a) := hf.contDiffAt
  have hh : ContinuousAt (fun w => fderiv ℝ (advance H) w (0,1)) (origin F a) :=
    (hd.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have he (d : Flow.Data) (x : ℝ) (he : DifferentiableAt ℝ (advance H) (d,x)) :
      deriv (fun r => advance H (d,r)) x = fderiv ℝ (advance H) (d,x) (0,1) :=
    (he.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x d).prodMk (hasDerivAt_id x))).deriv
  have hp : 0 < fderiv ℝ (advance H) (origin F a) (0,1) := by
    let d := (Flow.coefficients F,a)
    have hr : DifferentiableAt ℝ (fun t : ℝ => (Signed.endOf H (d,t)).1) 0 := by
      have hm : AnalyticAt ℝ (Signed.endOf H) (d,0) := Signed.end_analytic H
      exact (analyticAt_fst.comp (hm.comp (f:=fun r : ℝ => (d,r))
        (analyticAt_const.prod analyticAt_id))).differentiableAt
    have ht := (hasDerivAt_id' (0:ℝ)).fun_mul hr.hasDerivAt
    change 0 < fderiv ℝ (advance H) (d,0) (0,1)
    rw [←he d 0 hf.differentiableAt]
    change 0 < deriv (fun t => t * (Signed.endOf H (d,t)).1) 0
    rw [ht.deriv,show Signed.endOf H (d,0) = (1,0) from Signed.end_base H h]
    norm_num
  filter_upwards [hf.eventually_analyticAt,hh.eventually_const_lt hp] with w hw hk
  rw [he _ _ hw.differentiableAt]
  exact hk

theorem along (d : Flow.Data) (r : ℝ) (he : (Flow.field d.1).eval d.2 = 0) :
    (Flow.field d.1).eval (launch d.2 r) = r • (zoom (Flow.field d.1) d.2 r).eval (1,0) := by
  rw [show launch d.2 r = d.2 + r • (1,0) by ext <;> simp [launch],zoom_eval,he,zero_add]

include h in
theorem transverse : ∀ᶠ w in 𝓝 (origin F a), (Flow.field w.1.1).eval w.1.2 = 0 →
    w.2 ≠ 0 → ((Flow.field w.1.1).eval (launch w.1.2 w.2)).2 ≠ 0 := by
  let V := fun w : Flow.Data × ℝ => ((zoom (Flow.field w.1.1) w.1.2 w.2).eval (1,0)).2
  have hc : Continuous V := by
    unfold V Field.eval Poly.eval zoom dilatePoly Flow.field Poly.dx Poly.dy
    fun_prop
  have hv : V (origin F a) ≠ 0 := by
    simpa [V,origin,zoom_zero,Retention.jac] using h.ynz
  filter_upwards [hc.continuousAt.eventually_ne hv] with w hw he hr
  rw [along w.1 w.2 he]
  exact mul_ne_zero hr hw

include H h in
theorem hasRay : ∀ᶠ w in 𝓝 (origin F a), (Flow.field w.1.1).eval w.1.2 = 0 →
    0 < w.2 → HasRay (Flow.field w.1.1) w.1.2 w.2 := by
  have hh := H.first
  rw [←Signed.init] at hh
  have hc : ContinuousAt (advance H) (origin F a) :=
    continuousAt_snd.mul (Signed.end_analytic H).continuousAt.fst
  have htr : Tendsto (fun w => (w.1,advance H w)) (𝓝 (origin F a)) (𝓝 (origin F a)) := by
    simpa [advance,origin] using (continuousAt_fst.prodMk hc).tendsto
  filter_upwards [start_smooth.continuous.continuousAt.eventually hh,transverse h,
    htr.eventually (transverse h)] with w hw ha hb he hr
  obtain ⟨⟨hx,hy⟩,hh⟩ := hw ⟨zero_lt_one,rfl⟩
  change (zoom (Flow.field w.1.1) w.1.2 w.2).FirstHit Rotation.ray (1,0) (Signed.endOf H w) at hh
  have heq : Signed.endOf H w = ((Signed.endOf H w).1,0) := Prod.ext rfl hy
  change 0 < (Signed.endOf H w).1 at hx
  rw [heq] at hh
  have hp : 0 < advance H w := mul_pos hr hx
  have hhit := scale_hit hr he hh
  have hv := rayReturn_eq hp hhit
  exact ⟨hr,hv.symm ▸ hp,ha he hr.ne',by rw [hv]; exact hb he hp.ne',by rwa [hv]⟩

include h in
theorem track {ε : ℝ} (hε : 0 < ε) : ∀ᶠ w in 𝓝 (origin F a),
    (Flow.field w.1.1).eval w.1.2 = 0 → ∀ Γ, (Flow.field w.1.1).PeriodicOrbit Γ →
      launch w.1.2 w.2 ∈ Γ → launch w.1.2 (advance H w) ∈ Γ ∧
        (advance H w = w.2 → Γ ⊆ Metric.ball w.1.2 ε) := by
  filter_upwards [Signed.nearby H h,Signed.uniform_small H h hε] with w hw hb he Γ hΓ hm
  obtain ⟨z,hz,hmove,⟨T,hT,hper⟩,rfl⟩ := hΓ
  let L : Loop (Flow.field w.1.1) := ⟨z,hz,hmove,T,hT,hper⟩
  obtain ⟨hu,_,⟨_,hy⟩,hstart,hode⟩ := hw
  let f := fun t => w.1.2 + w.2 • Signed.path H w t
  have hin : f 0 = launch w.1.2 w.2 := by simp [f,hstart,launch]
  have hout : f (Signed.timeOf H w) = launch w.1.2 (advance H w) := by
    change w.1.2 + w.2 • Signed.endOf H w = _
    ext <;> simp [advance,hy]
  have hf : (Flow.field w.1.1).ArcODE f 0 (Signed.timeOf H w) := fun t ht => zoom_ode he (hode t ht)
  obtain ⟨v,hv⟩ := hm
  have heq : ∀ t ∈ Icc 0 (Signed.timeOf H w), z (t+v) = f t :=
    Field.segment_unique (fun t _ => hz.shift v t) hf (by simpa [hin])
  have hh : z (Signed.timeOf H w+v) = launch w.1.2 (advance H w) :=
    (heq _ (right_mem_Icc.mpr hu.le)).trans hout
  refine ⟨⟨_,hh⟩,fun he => ?_⟩
  rw [he,←hv] at hh
  have hp := L.period_of_hit hh
  rw [add_sub_cancel_right] at hp
  change Periodic z _ at hp
  rw [← hp.image_Icc hu v]
  rintro _ ⟨t,ht,rfl⟩
  have ht' : t-v ∈ Icc 0 (Signed.timeOf H w) := ⟨sub_nonneg.mpr ht.1,by linarith [ht.2]⟩
  have he := heq (t-v) ht'
  rw [sub_add_cancel] at he
  rw [he]
  simpa [f,dist_eq_norm] using hb (t-v) ht'

/-- An increasing map carrying a compact set of radii into itself
has a fixed point in that set. Taking the convex hull instead would
lose the identification of the periodic orbit. -/
theorem fixed_on {C : Set ℝ} {P : ℝ → ℝ} (hc : IsCompact C) (hn : C.Nonempty)
    (hm : MonotoneOn P C) (hp : ContinuousOn P C) (hs : MapsTo P C C) :
    ∃ x ∈ C, P x = x := by
  obtain ⟨a,ha,hb⟩ := hc.exists_isLeast hn
  let K := {x ∈ C | x ≤ P x}
  have hk : IsCompact K :=
    hc.of_isClosed_subset (hc.isClosed.isClosed_le continuousOn_id hp) (fun _ hx => hx.1)
  obtain ⟨x,⟨hx,hy⟩,hz⟩ := hk.exists_isGreatest ⟨a,ha,hb (hs ha)⟩
  exact ⟨x,hx,le_antisymm (hz ⟨hs hx,hm hx (hs hx) hy⟩) hy⟩

theorem root_iff (d : Flow.Data) {r : ℝ} (hr : r ≠ 0) :
    Signed.gap H (d,r) = 0 ↔ advance H (d,r) = r := by
  change (Signed.endOf H (d,r)).1 - 1 = 0 ↔ r*(Signed.endOf H (d,r)).1 = r
  rw [sub_eq_zero]
  exact ⟨fun h => by rw [h,mul_one],fun h => mul_left_cancel₀ hr (by simpa using h)⟩

include h in
theorem two_sides :
    ∃ ε > (0:ℝ), ∀ᶠ d in 𝓝 (Flow.coefficients F,a),
      (Flow.field d.1).eval d.2 = 0 → ∀ G, (Flow.field d.1).PeriodicOrbit G →
        Surrounds G d.2 → G ⊆ Metric.ball d.2 ε →
          ∃ x y, x < 0 ∧ 0 < y ∧ launch d.2 x ∈ G ∧ launch d.2 y ∈ G ∧
            Signed.gap H (d,x) = 0 ∧ Signed.gap H (d,y) = 0 := by
  obtain ⟨ε,hε,hh⟩ := prod_radius ((monotonic H h).and (track H h zero_lt_one))
  let R := ε/2
  have hR : 0 < R := half_pos hε
  refine ⟨R,hR,?_⟩
  filter_upwards [hh] with d hd he G hG hsur hsub
  let P := fun r => advance H (d,r)
  let I := Icc (-R) R
  have ha {x} (hx : x ∈ I) : |x| < ε := (abs_le.mpr hx).trans_lt (half_lt_self hε)
  have hp₀ : P 0 = 0 := by simp [P,advance]
  have hI : (0:ℝ) ∈ I := ⟨neg_nonpos.mpr hR.le,hR.le⟩
  have hp : ContinuousOn P I := fun x hx =>
    (differentiableAt_of_deriv_ne_zero (hd _ (ha hx)).1.ne').continuousAt.continuousWithinAt
  have hm : MonotoneOn P I := (strictMonoOn_of_deriv_pos (convex_Icc _ _) hp
    (fun x hx => (hd x (ha (interior_subset hx))).1)).monotoneOn
  have each (J : Set ℝ) (hJ : IsClosed J) (hPJ : ∀ x ∈ I, x ∈ J → P x ∈ J)
      (hne : ∃ x ∈ J, launch d.2 x ∈ G) :
      ∃ x ∈ J, x ≠ 0 ∧ launch d.2 x ∈ G ∧ Signed.gap H (d,x) = 0 := by
    let C := (launch d.2 ⁻¹' G) ∩ J
    have ht : Continuous (launch d.2) := by unfold launch; fun_prop
    have hcl : IsClosed C := ((Rotation.compact_orbit hG).isClosed.preimage ht).inter hJ
    have hC : C ⊆ I := by
      intro x hx
      have hdist := hsub hx.1
      rw [Metric.mem_ball,launch_dist] at hdist
      exact abs_le.mp hdist.le
    obtain ⟨v,hv,hv'⟩ := hne
    have hmap : MapsTo P C C := by
      intro x hx
      exact ⟨((hd x (ha (hC hx))).2 he G hG hx.1).1,hPJ _ (hC hx) hx.2⟩
    obtain ⟨x,hx,he⟩ := fixed_on (isCompact_Icc.of_isClosed_subset hcl hC) ⟨v,hv',hv⟩
      (hm.mono hC) (hp.mono hC) hmap
    have hn : x ≠ 0 := by
      intro hn
      have ht : launch d.2 x ∈ G := hx.1
      rw [hn,show launch d.2 0 = d.2 by ext <;> simp] at ht
      exact hsur.1 ht
    exact ⟨x,hx.2,hn,hx.1,(root_iff H _ hn).2 he⟩
  obtain ⟨x,hx,hy,hm'⟩ := launches hG hsur
  obtain ⟨r,hr,hr',hrm,hr₀⟩ := each (Iic 0) isClosed_Iic
    (fun _ h h' => (hm h hI h').trans_eq hp₀) ⟨x false,hx.le,hm' false⟩
  obtain ⟨t,ht,ht',htm,ht₀⟩ := each (Ici 0) isClosed_Ici
    (fun _ h h' => hp₀.symm.trans_le (hm hI h h')) ⟨x true,hy.le,hm' true⟩
  exact ⟨r,t,lt_of_le_of_ne hr hr',lt_of_le_of_ne' ht ht',hrm,htm,hr₀,ht₀⟩

end FourCycles.Confinement.Hopf
