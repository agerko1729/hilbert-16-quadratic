import WheelGraph261

/-! Weighted radial comparison with a regular part of the guard. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine

theorem weighted {v c : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn c (Icc a b))
    (hd : ∀ t ∈ Icc a b, ∃ d, HasDerivAt v d t ∧ d ≤ c t*v t) :
    ∃ k > 0, v b ≤ k*v a := by
  let w : ℝ → ℝ := fun t => c (projIcc a b hab t)
  have hw : Continuous w := hc.domRestrict.comp continuous_projIcc
  let G := fun t => v t * Real.exp (-duration w t)
  have he (t : ℝ) (ht : t ∈ Icc a b) : ∃ d, HasDerivAt G d t ∧ d ≤ 0 := by
    have hw' : w t = c t := by simp [w,projIcc_of_mem hab ht]
    obtain ⟨d,h₁,h₂⟩ := hd t ht
    have h := h₁.mul ((duration_deriv hw t).neg.exp)
    rw [hw'] at h
    refine ⟨(d-c t*v t)*Real.exp (-duration w t),h.congr_deriv (by simp; ring),?_⟩
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₂) (Real.exp_pos _).le
  have hm := antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (fun t ht => (he t ht).choose_spec.1.continuousAt.continuousWithinAt)
    (fun t ht => (he t (interior_subset ht)).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun t ht => (he t (interior_subset ht)).choose_spec.1.deriv.symm ▸
      (he t (interior_subset ht)).choose_spec.2)
  refine ⟨Real.exp (-duration w a) / Real.exp (-duration w b),by positivity,?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ (Real.exp_pos _)]
  simpa [G,mul_comm] using hm ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab

def Inward (f g : Coeff) := ∀ p, 0 ≤ wedge (vel g p) (vel f p)
theorem Inward.refl (f : Coeff) : Inward f f := by intro p; rw [wedge_fixed]

namespace Face
variable (B : Face) {f g : Coeff} {K : Set Plane} {z : ℝ → Space} {a b t : ℝ}

def gap (h : Guard g K) (z : ℝ → Space) (t : ℝ) :=
  B.X (affine (z t)) - B.radius h (B.u (affine (z t)))

def coeff (h : Guard g K) (f : Coeff) (z : ℝ → Space) (t : ℝ) :=
  let F := B.F f
  let x := B.X (affine (z t))
  let r := B.u (affine (z t))
  (z t).2 * (Polar.A F r + (x+B.radius h r)*Polar.P F r - B.slopeAt h r*Polar.H F r)

def patch (h : Guard g K) (z : ℝ → Space) (t : ℝ) :=
  0 < (z t).2 ∧ 0 < B.X (affine (z t)) ∧ 0 < spin g (B.boundary h (B.u (affine (z t))))

theorem patch_open (h : Guard g K) (hz : Trajectory f z) (ht : B.patch h z t) :
    ∀ᶠ s in 𝓝 t, B.patch h z s := by
  have h₀ := (hz.affine_rate ht.1.ne').continuousAt
  have hX := B.cont_x.continuousAt.comp h₀
  have hu := (B.cont_u ht.2.1.ne').comp (f:=affine ∘ z) h₀
  have hS := ((spin_cont g).comp (B.continuous_boundary h)).continuousAt.comp hu
  exact (continuousAt_const.eventually_lt hz.cont.snd.continuousAt ht.1).and
    ((continuousAt_const.eventually_lt hX ht.2.1).and (continuousAt_const.eventually_lt hS ht.2.2))

theorem coeff_cont (h : Guard g K) (hz : Trajectory f z) (ht : B.patch h z t) :
    ContinuousAt (B.coeff h f z) t := by
  have h₀ := (hz.affine_rate ht.1.ne').continuousAt
  have hX := B.cont_x.continuousAt.comp h₀
  have hu := (B.cont_u ht.2.1.ne').comp (f:=affine ∘ z) h₀
  have hR := (B.continuous_radius h).continuousAt.comp hu
  have hS := (B.slope_cont h ht.2.2).comp (f:=B.u ∘ affine ∘ z) hu
  have hP : Continuous (Polar.P (B.F f)) := by unfold Polar.P; fun_prop
  have hH : Continuous (Polar.H (B.F f)) := by unfold Polar.H Polar.Q Polar.P; fun_prop
  have hA : Continuous (Polar.A (B.F f)) := by unfold Polar.A; fun_prop
  exact hz.cont.snd.continuousAt.mul (((hA.continuousAt.comp hu).add
    ((hX.add hR).mul (hP.continuousAt.comp hu))).sub (hS.mul (hH.continuousAt.comp hu)))

theorem gap_rate (h : Guard g K) (hf : Rotor f) (hz : Trajectory f z) (ht : B.patch h z t) :
    let r := B.u (affine (z t))
    let R := B.radius h r
    HasDerivAt (B.gap h z) (B.coeff h f z t * B.gap h z t +
      (z t).2 * (R*B.growth f R r-B.slopeAt h r*B.angular f R r)) t := by
  obtain ⟨h₁,h₂⟩ := B.rates hf hz ht.1 ht.2.1
  have he := h₁.sub ((B.rim_d h ht.2.2).comp t h₂)
  exact he.congr_deriv (by simp only [comp_apply,gap,coeff,growth,angular,Polar.rate]; ring)

theorem residual (h : Guard g K) (hf : Rotor f) (hin : Inward f g)
    {r : ℝ} (hr : 0 < spin g (B.boundary h r)) :
    B.radius h r*B.growth f (B.radius h r) r ≤ B.slopeAt h r*B.angular f (B.radius h r) r := by
  have hp := B.pos h r
  have hs := B.positive h.toRotor _ _ hr
  have he := B.inward hf h.toRotor hp (hin (B.boundary h r))
  rw [slopeAt,div_mul_eq_mul_div,le_div_iff₀ hs]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left he hp.le

theorem stays_neg (h : Guard g K) (hf : Rotor f) (hin : Inward f g) (hz : Trajectory f z)
    (hab : a ≤ b) (hp : ∀ t ∈ Icc a b, B.patch h z t) (ha : B.gap h z a < 0) :
    B.gap h z b < 0 := by
  obtain ⟨k,hk,he⟩ := weighted (v:=B.gap h z) hab
    (fun t ht => (B.coeff_cont h hz (hp t ht)).continuousWithinAt) (by
      intro t ht
      have hw := hp t ht
      refine ⟨_,B.gap_rate h hf hz hw,add_le_of_nonpos_right ?_⟩
      exact mul_nonpos_of_nonneg_of_nonpos hw.1.le (sub_nonpos.mpr (B.residual h hf hin hw.2.2)))
  exact he.trans_lt (mul_neg_of_pos_of_neg hk ha)

theorem stays_zero (h : Guard f K) (hz : Trajectory f z)
    (hab : a ≤ b) (hp : ∀ t ∈ Icc a b, B.patch h z t) :
    B.gap h z a = 0 ↔ B.gap h z b = 0 := by
  let v := B.gap h z
  let c := B.coeff h f z
  have hc : ContinuousOn c (Icc a b) := fun t ht => (B.coeff_cont h hz (hp t ht)).continuousWithinAt
  have hd (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt v (c t*v t) t := by
    have hs := B.positive h.toRotor _ _ (hp t ht).2.2
    have hr := B.gap_rate h h.toRotor hz (hp t ht)
    dsimp only at hr
    rw [slopeAt,div_mul_cancel₀ _ hs.ne',sub_self,mul_zero,add_zero] at hr
    exact hr
  obtain ⟨j,hj,he⟩ := weighted hab hc (fun t ht => ⟨_,hd t ht,le_rfl⟩)
  obtain ⟨k,hk,he'⟩ := weighted (v:=fun t => -v t) hab hc
    (fun t ht => ⟨_,(hd t ht).neg,by simp⟩)
  change v a = 0 ↔ v b = 0
  constructor
  · intro ha
    rw [ha] at he he'
    linarith only [he,he']
  · intro hb
    rw [hb] at he he'
    exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith only [he']) hk)
      (nonneg_of_mul_nonneg_right he hj)

end Face
end Chambers.Wheel
