import DivisorRim261
import Flux261

/-! A strictly crossed divisor missing one half-ray is absent
from the closed radial disk. Maximize the angular coordinate
on the compact forbidden locus. At a rim corner the radius
may have no derivative, but the angular coordinate still does. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine Chambers.Sense
variable {f : Coeff} {K : Set Plane}

private theorem rise {u : ℝ → ℝ} {k : ℝ} (hd : HasDerivAt u k 0) (hk : 0 < k) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), u 0 < u t := by
  filter_upwards [hd.tendsto_slope_zero_right.eventually (eventually_gt_nhds hk),
    self_mem_nhdsWithin] with t ht hpos
  simp only [zero_add,smul_eq_mul] at ht
  exact sub_pos.mp (pos_of_mul_pos_right ht (inv_pos.mpr hpos).le)

theorem stereo_scale (v p : Plane) {r : ℝ} (hr : 0 < r) :
    stereographic v (r • p) = stereographic v p := by
  have hlen : length v (r • p) = r*length v p := by
    unfold length
    rw [show Affine.sq v * Affine.sq (r • p) = r^2*(Affine.sq v*Affine.sq p) by simp [Affine.sq]; ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hr.le]
  have he : gap v (r • p) = r*gap v p := by
    unfold gap
    rw [hlen]
    simp [Collar.dot]
    ring
  unfold stereographic
  rw [he,show -wedge v (r • p) = r*(-wedge v p) by simp [wedge]; ring,mul_div_mul_left _ _ hr.ne']

private theorem stereo_deriv {v p q : Plane} {z : ℝ → Plane} (hv : v ≠ 0) (hp : p ≠ 0)
    (hg : 0 < gap v p) (hs : 0 < wedge p q) (hz : z 0 = p) (hd : HasDerivAt z q 0) :
    ∃ k > (0:ℝ), HasDerivAt (stereographic v ∘ z) k 0 := by
  subst p
  rw [Sense.split hp q] at hd
  have hl : 0 < length v (z 0) := Real.sqrt_pos.mpr (mul_pos (sq_pos hv) (sq_pos hp))
  exact ⟨_,div_pos (mul_pos (div_pos hs (sq_pos hp)) hl) hg,stereo_rate hd hv hp hg.ne'⟩

theorem Guard.sweeps (h : Guard f K) {v p : Plane} (hv : v ≠ 0) (hp : p ≠ 0)
    (hg : 0 < gap v p) (hm : p ∈ closure (inner K)) :
    ∃ z : ℝ → Plane, z 0 = p ∧ ContinuousAt z 0 ∧ (∀ᶠ t in 𝓝 0, z t ∈ closure (inner K)) ∧
      (∃ k > (0:ℝ), HasDerivAt (stereographic v ∘ z) k 0) ∧
      (vel f p ≠ 0 → ∃ k > (0:ℝ), HasDerivAt z (k • vel f p) 0) := by
  rcases h.closure_cases hm with hi|hb
  · let z := Flux.ray p (vel f p)
    have hd : HasDerivAt z (vel f p) 0 := Flux.ray_deriv _ _ _
    have he : z 0 = p := by simp [z,Flux.ray]
    have ht : Tendsto z (𝓝 0) (𝓝 p) := he ▸ hd.continuousAt.tendsto
    refine ⟨z,he,hd.continuousAt,?_,stereo_deriv hv hp hg (h.positive hi hp) he hd,
      fun _ => ⟨1,zero_lt_one,by rwa [one_smul]⟩⟩
    filter_upwards [ht.eventually ((inner_open h.finiteSize.isClosed).mem_nhds hi)] with t ht
    exact subset_closure ht
  let B : Face := ⟨p,hp⟩
  have h₀ : B.boundary h 0 = p := B.boundary_start h hb
  refine ⟨B.boundary h,h₀,(B.continuous_boundary h).continuousAt,
    Eventually.of_forall (fun t => Guard.rim_closure (B.mem h t)),?_,?_⟩
  · have he : stereographic v ∘ B.boundary h = stereographic v ∘ B.dir := by
      funext r
      exact stereo_scale v _ (B.pos h _)
    rw [he]
    apply stereo_deriv hv hp hg (q:=perp p) _ _ (B.dir_deriv 0)
    · rw [wedge_perp]; exact sq_pos hp
    · simp [B,Face.dir,Face.M,act]
  intro hn
  have hs : 0 < spin f (B.boundary h 0) := by rw [h₀]; exact (h.moving hb).resolve_right hn
  obtain ⟨k,hk,hd⟩ := B.boundary_d h 0 hs
  rw [h₀] at hd
  exact ⟨k,hk,hd⟩

theorem Guard.divisor (h : Guard f K) (V : Plane → ℝ) (hd : Differentiable ℝ V)
    {e : ℝ} (he : e ≠ 0) (hv : ∀ p, V p = 0 → e * fderiv ℝ V p (vel f p) < 0)
    {v : Plane} (hn : v ≠ 0) (hp : ∀ t ≥ (0:ℝ), 0 < V (t • v)) :
    ∀ p ∈ closure (inner K), 0 < V p := by
  intro a ha
  by_contra! ha'
  let Z := closure (inner K) ∩ {x | V x ≤ 0}
  have hh : IsCompact Z := h.compact_inner.inter_right (isClosed_le hd.continuous continuous_const)
  have hne (x) (hx : x ∈ Z) : x ≠ 0 := by
    rintro rfl
    exact (show 0 < V 0 by simpa using hp 0 le_rfl).not_ge hx.2
  have hg (x) (hx : x ∈ Z) : 0 < gap v x := by
    apply gap_pos hn (hne x hx)
    rintro ⟨s,hs,rfl⟩
    exact (hp s hs.le).not_ge hx.2
  let A := fun x => e * stereographic v x
  have hc : ContinuousOn A Z := fun x hx =>
    (continuousAt_const.mul (stereo_cont (hg x hx).ne')).continuousWithinAt
  obtain ⟨p,hp,hm⟩ := hh.exists_isMaxOn ⟨a,ha,ha'⟩ hc
  obtain ⟨z,hz,hcont,hK,⟨k,hk,hang⟩,hmove⟩ := h.sweeps hn (hne _ hp) (hg _ hp) hp.1
  let r := fun t => e*t
  have hr : HasDerivAt r e 0 := by simpa [r] using (hasDerivAt_id' (0:ℝ)).const_mul e
  have hr₀ : r 0 = 0 := mul_zero _
  have ht : Tendsto r (𝓝[>] 0) (𝓝 0) := by
    have hh := hr.continuousAt.tendsto
    rw [hr₀] at hh
    exact hh.mono_left nhdsWithin_le_nhds
  have hinc : HasDerivAt (A ∘ z ∘ r) (e*(k*e)) 0 := by
    exact ((hang.comp_of_eq 0 hr hr₀.symm).const_mul e)
  have hstrict := rise hinc (show 0 < e*(k*e) by rw [mul_left_comm]; exact mul_pos hk (mul_self_pos.mpr he))
  have hV : ∀ᶠ t in 𝓝[>] (0:ℝ), V (z (r t)) ≤ 0 := by
    rcases lt_or_eq_of_le (show V p ≤ 0 from hp.2) with hh|hh
    · have hc := (hd.continuous.continuousAt.comp hcont).eventually_lt_const (by simpa [hz] using hh)
      exact (ht.eventually hc).mono fun _ h => h.le
    have hv' := hv _ hh
    have hne : vel f p ≠ 0 := by intro he; simp [he] at hv'
    obtain ⟨u,hu,hu'⟩ := hmove hne
    have hder := ((hd p).hasFDerivAt.comp_hasDerivAt_of_eq 0 hu' hz.symm).comp_of_eq 0 hr hr₀.symm
    have hpos : 0 < -(fderiv ℝ V p (u • vel f p)*e) := by
      rw [map_smul,smul_eq_mul,neg_pos,mul_right_comm,mul_assoc]
      exact mul_neg_of_pos_of_neg hu hv'
    filter_upwards [rise hder.neg hpos] with t ht
    simpa [hr₀,hz,hh] using ht.le
  obtain ⟨t,hs,hK,hV⟩ := (hstrict.and ((ht.eventually hK).and hV)).exists
  simp only [comp_apply,hr₀,hz] at hs
  exact hs.not_ge (hm ⟨hK,hV⟩)

end Chambers.Wheel
