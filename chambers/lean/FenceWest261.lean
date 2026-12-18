import FenceTrap261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Fence
open Chambers.Affine
open Chambers.Single (X Y west east cY)
variable {r : Data} {m : Plane} {f : Coeff} {z : ℝ → Space}

theorem starts {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (ht : Tendsto g atBot (𝓝 0)) (hd : ∀ᶠ t in atBot, g t ≤ 0 → 0 < deriv g t) :
    ∀ᶠ t in atBot, 0 < g t := by
  obtain ⟨b,hb⟩ := eventually_atBot.1 hd
  have hh (t : ℝ) (h : t ≤ b) : 0 ≤ g t := by
    by_contra! he
    obtain ⟨s,hs,hu⟩ := ((eventually_lt_atBot t).and (ht.eventually (eventually_gt_nhds he))).exists
    let P := fun u => g u - g t
    have hp (u : ℝ) : HasDerivAt P (deriv g u) u := (hg u).hasDerivAt.sub_const _
    have hu' (u : ℝ) (ha : u ∈ Icc s t) (hc : P u=0) : 0 < deriv P u := by
      rw [(hp u).deriv]
      exact hb u (ha.2.trans h) ((sub_eq_zero.mp hc).le.trans he.le)
    have hh := FourCycles.Excursion.upcross hs (fun u _ => (hp u).differentiableAt) hu' (sub_nonneg.mpr hu.le)
    simp [P] at hh
  filter_upwards [eventually_le_atBot b] with t hx
  have h : t-1 < t := by linarith
  exact FourCycles.Excursion.upcross h (fun u _ => hg u) (fun u hu he => hb u (hu.2.trans hx) he.le)
    (hh _ (h.le.trans hx))

namespace View
variable (h : View r m f)
include h

theorem west_values : X m west - radial f west < 0 ∧ r.factor f m west < 0 ∧
    r.rail m west < 0 ∧ Y m west = 0 ∧ r.V m west = 0 := by
  have he : radial f west = -r.p.q := by
    unfold radial west; rw [h.high]; simp [hom,Offset.Raw.make]
  unfold Data.factor
  rw [he]
  simp [Data.V,Data.rail,west,X,Y]
  constructor <;> linarith [h.hi]

theorem launch_west (hz : Trajectory f z) (hw : ∀ t, 0 < (z t).2)
    (ha : Tendsto z atBot (𝓝 west)) : ∃ t, 0 < Y m (z t) ∧ r.V m (z t) ≤ 0 := by
  obtain ⟨hx,hf,hr,hy,hv⟩ := h.west_values
  have hc : Continuous (fun u => X m u - radial f u) := by unfold X radial hom; fun_prop
  have hb := ha.eventually (hc.continuousAt.eventually_lt_const hx)
  have h₁ : ∀ᶠ t in atBot, 0 < Y m (z t) := by
    have hd := ((cY m).tendsto west).comp ha
    rw [hy] at hd
    apply starts (fun t => (h.rate hz t).differentiableAt) hd
    filter_upwards [hb] with t ht he
    rw [(h.rate hz t).deriv]
    exact add_pos_of_nonneg_of_pos (mul_nonneg_of_nonpos_of_nonpos ht.le he)
      (mul_pos h.offset (sq_pos_of_pos (hw t)))
  have h₂ : ∀ᶠ t in atBot, 0 < -r.V m (z t) := by
    have hd := (((r.V_cont m).tendsto west).comp ha).neg
    rw [hv,neg_zero] at hd
    apply starts (fun t => (h.wall hz t).neg.differentiableAt) hd
    filter_upwards [h₁,ha.eventually ((r.factor_cont f m).continuousAt.eventually_lt_const hf),
      ha.eventually ((r.rail_cont m).continuousAt.eventually_lt_const hr)] with t ht he hu h₀
    rw [(h.wall hz t).neg.deriv]
    exact neg_pos.mpr (add_neg (add_neg_of_nonpos_of_neg
      (mul_nonpos_of_nonpos_of_nonneg he.le (neg_nonpos.mp h₀))
      (mul_neg_of_neg_of_pos (h.quad _ _ ht.ne') ht))
      (mul_neg_of_pos_of_neg (mul_pos h.drift (sq_pos_of_pos (hw t))) hu))
  obtain ⟨t,ha,hb⟩ := (h₁.and h₂).exists
  exact ⟨t,ha,(neg_pos.mp hb).le⟩

theorem west_finite (hz : Trajectory f z) (hw : ∀ t, 0 < (z t).2)
    (ha : Tendsto z atBot (𝓝 west)) {u : Space} (hb : Tendsto z atTop (𝓝 u)) : 0 < u.2 := by
  obtain ⟨t,hy,hv⟩ := h.launch_west hz hw ha
  have hh := h.stays (hz.shift t) (by simpa using hw t) (by simpa using hy) (by simpa using hv)
  have hd : Tendsto (fun s => z (s+t)) atTop (𝓝 u) := hb.comp (tendsto_atTop_add_const_right _ t tendsto_id)
  exact hh u hd.mapClusterPt

end View
end Chambers.Fence
