import CrowdClear261

/-! A homoclinic arc cannot end twice at a simple stationary
point of a rectangular invariant axis. The transverse scalar
equation repels on at least one of the two tails. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
open Offset (Raw)
variable {u v : ℝ → ℝ} {r : ℝ}

theorem straight_decay (hv : Continuous v) (h : ∀ t, HasDerivAt u (v t*u t) t)
    (hl : Tendsto u atTop (𝓝 0)) (hr : ∀ᶠ t in atTop,0≤v t) (t : ℝ) : u t=0 := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 hr
  let y := fun t=>u t ^2
  have hc : Differentiable ℝ y := fun t=>((h t).pow 2).differentiableAt
  have hm : MonotoneOn y (Ici a) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) hc.continuous.continuousOn hc.differentiableOn ?_
    intro z hz
    have hh := ((h z).pow 2).deriv
    change deriv y z=_ at hh
    rw [hh]
    norm_num
    linarith only [mul_nonneg (ha _ (interior_subset hz)) (sq_nonneg (u z))]
  have he : y a≤0 := ge_of_tendsto (show Tendsto y atTop (𝓝 0) by simpa [y] using hl.pow 2)
    ((eventually_ge_atTop a).mono (fun z hz=>hm (mem_Ici.mpr le_rfl) hz hz))
  have h₀ : u a=0 := by unfold y at he;nlinarith only [he]
  have ht := Barrier.linear_constant hv h t a
  rw [h₀,mul_zero] at ht
  exact (mul_eq_zero.mp ht).resolve_left (Barrier.scale_pos _ _).ne'

theorem axis_decay (hv : Continuous v) (h : ∀ t,HasDerivAt u (v t*u t) t)
    (hl : Tendsto u atTop (𝓝 0)) (hk : Tendsto u atBot (𝓝 0))
    (hs : (∀ᶠ t in atTop,0≤v t) ∨ (∀ᶠ t in atBot,v t≤0)) (t : ℝ) : u t=0 := by
  rcases hs with hs|hs
  · exact straight_decay hv h hl hs t
  have hb : ∀ t, HasDerivAt (fun s=>u (-s)) (-v (-t)*u (-t)) t := by
    intro s;exact ((h _).comp s (hasDerivAt_neg s)).congr_deriv (by ring)
  have he := straight_decay (u:=fun s=>u (-s)) (v:=fun s=> -v (-s)) (by fun_prop) hb
    (hk.comp tendsto_neg_atTop_atBot) ((tendsto_neg_atTop_atBot.eventually hs).mono (fun _ h=>neg_nonneg.mpr h)) (-t)
  simpa using he

variable {p : Raw} {z : ℝ → Space} {m : Plane}
theorem on_axis (hp : p.g=0) (hy : m.2=0) (hx : m.1≠0) (h : Trajectory p.make z)
    (hz : ∀ t,0<(z t).2) (hl : Tendsto (affine ∘ z) atBot (𝓝 m))
    (hr : Tendsto (affine ∘ z) atTop (𝓝 m)) : False := by
  let X (t : ℝ) := (affine (z t)).1
  let Y (t : ℝ) := (affine (z t)).2
  let V (t : ℝ) := (z t).2*X t
  have ht (t) := h.affine_rate (hz t).ne'
  have hc : Continuous z := continuous_iff_continuousAt.mpr (fun t=>(h.ode t).continuousAt)
  have he : Continuous (affine ∘ z) := continuous_iff_continuousAt.mpr fun t=>(ht t).continuousAt
  have hv : Continuous V := hc.snd.mul he.fst
  have hw (t) : HasDerivAt Y (V t*Y t) t := by
    apply HasDerivAt.congr_deriv (ht t).snd
    simp [vel,hom,Raw.make,V,X,Y,hp];ring
  have hu : (∀ᶠ t in atTop,0≤V t) ∨ (∀ᶠ t in atBot,V t≤0) := by
    rcases lt_or_gt_of_ne hx with hx|hx
    · right;exact (hl.fst_nhds.eventually (Iio_mem_nhds hx)).mono (fun t hh=>mul_nonpos_of_nonneg_of_nonpos (hz t).le hh.le)
    left;exact (hr.fst_nhds.eventually (Ioi_mem_nhds hx)).mono (fun t hh=>mul_nonneg (hz t).le hh.le)
  have hh := axis_decay hv hw (hy ▸ hr.snd_nhds) (hy ▸ hl.snd_nhds) hu
  have hder (t) : deriv (fun s=>X s-m.1) t≠0 := by
    have hu := h.affine_moving (hz t).ne'
    have hæ : (vel p.make (affine (z t))).2=0 := by
      have hk : (affine (z t)).2=0 := hh t
      simp [vel,hom,Raw.make,hp,hk]
    have hê : (vel p.make (affine (z t))).1≠0 := fun he=>hu (Prod.ext he hæ)
    have hD : HasDerivAt X ((z t).2 * (vel p.make (affine (z t))).1) t := (ht t).fst
    exact (hD.sub_const m.1).deriv.trans_ne (mul_ne_zero (hz t).ne' hê)
  have hL : Barrier.Ends (fun t=>(X t-m.1)^2) := by
    right;constructor
    · simpa only [sub_self,zero_pow (by norm_num : 2≠0),Function.comp_apply] using (hl.fst_nhds.sub_const m.1).pow 2
    simpa only [sub_self,zero_pow (by norm_num : 2≠0),Function.comp_apply] using (hr.fst_nhds.sub_const m.1).pow 2
  exact Barrier.cannot_return hL hder
end Chambers.Fence.Crowd
