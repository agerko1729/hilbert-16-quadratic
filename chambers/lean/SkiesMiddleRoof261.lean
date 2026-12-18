import SkiesMiddleWell261

/-! Complementary angular cuts bounding the central well. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Trine.Data
open Chambers.Affine Chart Wheel
variable {w : Data} {q : Space} {S : Set Space}
def coneQ (w : Data) (c i : ℝ) (q : Space) := min (Gain.Z q-c) (i*w.railQ q)
theorem contRail (w : Data) (hy : q.1.2 ≠ 0) : ContinuousAt w.railQ q :=
  (cX _ hy).sub ((continuousAt_const.sub (cZ hy)).mul (continuousAt_const.sub (cZ hy)))

namespace Roots
variable (h : w.Roots) {c i : ℝ} {z : ℝ → Space} {t : ℝ}
include h

theorem orientQ (hS : Ribbon w.f w.q S) (hb : w.B<c) (ha : c<w.A) (hi : i ≠ 0) :
    Ribbon.Sided S (w.coneQ c i) := by
  have hh (q : Space) (hq : q ∈ S) := (h.rotQ hS hq).ne'
  apply hS.test (fun q hq => ((cZ (hh _ hq)).sub continuousAt_const).min
    (continuousAt_const.mul (w.contRail (hh _ hq)))) (-i) (neg_ne_zero.mpr hi)
  intro z t hq hz he
  have h₁ : 0 ≤ Gain.Z (z t)-c := he.symm.trans_le (min_le_left _ _)
  have h₂ : 0 ≤ i*w.railQ (z t) := he.symm.trans_le (min_le_right _ _)
  have h₃ := h.rail_ne hS hq (hb.trans_le (sub_nonneg.mp h₁))
  have h₄ := h₂.lt_of_ne' (mul_ne_zero hi h₃)
  have he' : Gain.Z (z t)-c = 0 := by
    by_contra hn
    exact (lt_min (h₁.lt_of_ne' hn) h₄).ne' he
  have hj : Gain.Z (z t)=c := sub_eq_zero.mp he'
  have hu : 0 < i*Gain.X w.f (z t) := by
    rcases mul_pos_iff.mp h₄ with hp|hp
    · have hl : 0 < w.lineQ (Gain.Z (z t)) := by
        rw [hj];exact mul_pos_of_neg_of_neg (sub_neg.mpr (h.hB.trans hb)) (sub_neg.mpr hb)
      exact mul_pos hp.1 (hl.trans (sub_pos.mp hp.2))
    exact mul_pos_of_neg_of_neg hp.1
      (h.stripQ hS (hj.symm ▸ hb) (hj.symm ▸ ha) (h.turnQ hS hq) (sub_nonpos.mp hp.2.le))
  have hd := (h.dZ hz (hh _ hq)).sub_const c
  have hg : (w.coneQ c i ∘ z) =ᶠ[𝓝 t] (fun s => Gain.Z (z s)-c) := by
    have hc' : ContinuousAt (fun t => i*w.railQ (z t)) t :=
      continuousAt_const.mul ((w.contRail (hh _ hq)).comp hz.continuousAt)
    filter_upwards [hd.continuousAt.eventually_lt hc' (he'.trans_lt h₄)] with s hs
    exact min_eq_left hs.le
  change 0 < -i*deriv (w.coneQ c i ∘ z) t
  simp only [comp_apply] at hd
  rw [hg.deriv_eq,hd.deriv,hj]
  linarith only [mul_pos (mul_pos hu (h.rotQ hS hq)) (h.posB.trans hb)]

theorem meetsQ (hS : Ribbon w.f w.q S) : ∃ q ∈ S, Gain.Z q = w.C := by
  obtain ⟨q,hq,u,_,he⟩ := hS.ray (v:=(1,0)) (by simp)
  refine ⟨q,hq,(div_eq_iff (h.rotQ hS hq).ne').mpr ?_⟩
  have hu := congrArg Prod.snd he
  simp [Sense.vector,w.zenith] at hu
  field_simp [h.hC.ne'] at hu
  linarith only [hu]

theorem roofQ (hS : Ribbon w.f w.q S) (hq : q∈S) : Gain.Z q≤w.B := by
  by_contra! ht
  obtain ⟨c,hb,hc⟩ := exists_between (lt_min ht h.hA)
  let i := w.railQ q
  have hi := h.rail_ne hS hq ht
  have hp : 0<w.coneQ c i q := lt_min (sub_pos.mpr (hc.trans_le (min_le_left _ _))) (mul_self_pos.mpr hi)
  obtain ⟨v,hv,he⟩ := h.meetsQ hS
  rcases h.orientQ hS hb (hc.trans_le (min_le_right _ _)) hi with hh|hh
  · exact (hh _ hv).not_gt ((min_le_left _ _).trans_lt (by rw [he]; exact sub_neg.mpr (h.hB.trans hb)))
  exact hp.not_gt (hh q hq)

theorem strictQ (hc : Ribbon w.f w.q S) (hz : Trajectory w.f z) (hm : ∀ t, z t ∈ S)
    (t : ℝ) : Gain.Z (z t)<w.B := by
  have hw (s : ℝ) := h.roofQ hc (hm s)
  have hy := h.rotQ hc (hm t)
  refine (hw t).lt_of_ne ?_
  intro he
  have hu : IsLocalMax (Gain.Z ∘ z) t := Eventually.of_forall fun s => (hw s).trans_eq he.symm
  have hd := (h.dZ (hz.ode t) hy.ne').deriv
  rw [hu.deriv_eq_zero,he] at hd
  have ha : Gain.X w.f (z t)=0 := ((mul_eq_zero.mp ((mul_eq_zero.mp hd.symm).resolve_right h.posB.ne')).resolve_left
    (neg_ne_zero.mpr hy.ne'))
  exact hz.moving t (Gain.zero h.chart.1 hy.ne' ha (by rw [h.R₁,he,sub_self];ring))

theorem middle_need {G : Set Plane} (hc : Binest.Circle w.f w.q G) {x : Plane} (hx : x∈G) : 1/w.B<x.2 := by
  obtain ⟨z,T,hz,he,hr⟩ := ribbon_lift hc.orbit hc.zero hc.around
  obtain ⟨t,rfl⟩ := he.symm.subset hx
  have hy := h.rotQ hr (mem_range_self t)
  apply (div_lt_div_iff₀ h.posB (hz.interior t)).mpr
  linarith only [(div_lt_iff₀ hy).mp (h.strictQ hr hz.toTrajectory mem_range_self t)]
end Roots
end Chambers.Trine.Data