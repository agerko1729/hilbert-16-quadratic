import SkiesMiddleCross261

/-! A vanishing endpoint at the saddle is controlled by
the derivative after subtracting an exact vertical differential. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Mast
open Chambers.Affine Chart Wheel Trine
variable {w : Data} (r : Mast w) (h : w.Roots) {q v : Space} {z : ℝ→Space} {N : Network w.f}

theorem limit_R {u : ℝ→ℝ} (hd : ∀ᶠ t in atTop,0<u t ∧ 0<deriv u t) (hi : Tendsto u atTop (𝓝 0)) : False := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp hd
  have hf (t : ℝ) (ht : b≤t) := differentiableAt_of_deriv_ne_zero (hb t ht).2.ne'
  have hg : MonotoneOn u (Ici b) :=
    monotoneOn_of_deriv_nonneg (convex_Ici b) (fun t ht=>(hf _ ht).continuousAt.continuousWithinAt)
      (fun t ht=>(hf _ (show t∈Ici b from interior_subset ht)).differentiableWithinAt)
      (fun t ht=>(hb _ (show t∈Ici b from interior_subset ht)).2.le)
  exact (hb b le_rfl).1.not_ge (ge_of_tendsto hi ((eventually_ge_atTop b).mono fun _ ht=>hg (mem_Ici.mpr le_rfl) ht ht))
theorem limit_L {u : ℝ→ℝ} (hd : ∀ᶠ t in atBot,u t<0 ∧ 0<deriv u t) (hi : Tendsto u atBot (𝓝 0)) : False := by
  obtain ⟨b,hb⟩ := eventually_atBot.mp hd
  have hf (t : ℝ) (ht : t≤b) := differentiableAt_of_deriv_ne_zero (hb t ht).2.ne'
  have hg : MonotoneOn u (Iic b) :=
    monotoneOn_of_deriv_nonneg (convex_Iic b) (fun t ht=>(hf _ ht).continuousAt.continuousWithinAt)
      (fun t ht=>(hf _ (show t∈Iic b from interior_subset ht)).differentiableWithinAt)
      (fun t ht=>(hb _ (show t∈Iic b from interior_subset ht)).2.le)
  exact (hb b le_rfl).1.not_ge (le_of_tendsto hi ((eventually_le_atBot b).mono fun _ ht=>hg (mem_Iic.mpr ht) (mem_Iic.mpr le_rfl) ht))

variable (hN : N.Pivot w.q) (e : N.Track q v z) (hd : r.δ≠0)
include h hN e hd
theorem stays {s t : ℝ} (ht : s<t) (hp : 0≤r.tick (z s)) : 0<r.tick (z t) := by
  have hr : Ribbon w.f w.q N.support := .inr ⟨_,hN,rfl⟩
  exact Ribbon.rise (u:=r.tick ∘ z) (r.cTick.comp e.orbit.cont)
    (fun u=>r.cross h (e.orbit.ode u) (h.rotQ hr (N.track_mem e u)) (e.orbit.mem u).2
      (h.strictQ hr e.orbit (N.track_mem e) u) hd) ht hp

theorem gauge_rises {t : ℝ} (hw : 0<(z t).2) (hb : 0<r.σ*r.branch (affine (z t)))
    (hm : 0<r.σ*r.tick (z t)) :
    0<r.σ*r.gauge (affine (z t)) ∧ 0<deriv (r.gauge ∘ (affine ∘ z)) t := by
  have hr : Ribbon w.f w.q N.support := .inr ⟨_,hN,rfl⟩
  have he := h.strictQ hr e.orbit (N.track_mem e) t
  have hp := h.rotQ hr (N.track_mem e t)
  have hy : 1/w.B<(affine (z t)).2 := by
    apply (div_lt_div_iff₀ h.posB hw).mpr
    linarith only [(div_lt_iff₀ hp).mp he]
  rw [r.finiteJ _ hw.ne',mul_left_comm] at hm
  have hh := pos_of_mul_pos_right hm hw.le
  constructor
  · unfold gauge
    linarith only [hh,mul_pos (mul_pos (sq_pos_of_ne_zero r.ne) (sq_pos_of_ne_zero hd)) (sub_pos.mpr hy)]
  rw [(r.dGauge h (e.orbit.affine_rate hw.ne')).deriv]
  apply pos_of_mul_pos_right _ (sq_nonneg r.σ)
  simp only [comp_apply]
  linarith only [mul_pos (mul_pos (mul_pos hw h.posK) hb) hh]

theorem comes (hf : 0<v.2) (ho : r.σ=1) (t : ℝ) : r.tick (z t)<0 := by
  have ha : ContinuousAt affine v := by unfold affine;fun_prop (disch := exact hf.ne')
  have hv : Tendsto (affine ∘ z) atTop (𝓝 w.s) := (h.knot_id e.right hf) ▸ ha.tendsto.comp e.stop
  have hi := (r.cGauge.tendsto _).comp hv
  rw [r.gauge_zero h] at hi
  by_contra! hn
  apply limit_R _ hi
  have hh := (continuous_snd.continuousAt.tendsto.comp e.stop).eventually (eventually_gt_nhds hf)
  have hb := ((continuous_const.mul r.cBranch).tendsto _ |>.comp hv).eventually (eventually_gt_nhds (r.branch_s h))
  filter_upwards [hh,hb,eventually_gt_atTop t] with u hu hb ht
  have hp := r.gauge_rises h hN e hd hu hb (by rw [ho,one_mul];exact r.stays h hN e hd ht hn)
  rwa [ho,one_mul] at hp

theorem goes (hf : 0<q.2) (ho : r.σ= -1) (t : ℝ) : 0<r.tick (z t) := by
  have ha : ContinuousAt affine q := by unfold affine;fun_prop (disch := exact hf.ne')
  have hv : Tendsto (affine ∘ z) atBot (𝓝 w.s) := (h.knot_id e.left hf) ▸ ha.tendsto.comp e.start
  have hi := (r.cGauge.tendsto _).comp hv
  rw [r.gauge_zero h] at hi
  by_contra! hn
  apply limit_L _ hi
  have hh := (continuous_snd.continuousAt.tendsto.comp e.start).eventually (eventually_gt_nhds hf)
  have hb := ((continuous_const.mul r.cBranch).tendsto _ |>.comp hv).eventually (eventually_gt_nhds (r.branch_s h))
  filter_upwards [hh,hb,eventually_lt_atBot t] with u hu hb ht
  have hP : r.tick (z u)<0 := lt_of_not_ge (fun he=>hn.not_gt (r.stays h hN e hd ht he))
  have hp := r.gauge_rises h hN e hd hu hb (by rw [ho,neg_one_mul];exact neg_pos.mpr hP)
  rwa [ho,neg_one_mul,neg_pos] at hp
end Chambers.Skies.Median.Mast