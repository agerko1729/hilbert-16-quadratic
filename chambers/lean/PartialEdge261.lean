import PartialWithin261

/-! The localized form of the inward comparison at a fixed
saddle vertex, using incoming rays. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel.Face
open Chambers.Affine
variable (B : Face) {f g : Coeff} {K : Set Plane} {z : ℝ → Space} {r x t : ℝ}

theorem compare_local (h : Guard g K) (hf : Rotor f) (hin : PartialTurn f g K) (hx : 0 < x)
    (hlo : x < B.radius h r) (hw : 0 < spin g (B.boundary h r))
    (hpos : 0 < spin f (B.point r x)) (hd : Polar.D (B.F g) r < 0) :
    B.radius h r * B.growth f x r ≤ B.slopeAt h r * B.angular f x r := by
  let R := B.radius h r
  have hR : 0 < R := B.pos h r
  have h₀ : 0 < B.angular g R r := B.positive h.toRotor _ _ hw
  have h₁ := B.positive hf _ _ hpos
  have h₂ := B.positive h.toRotor x r (h.positive ((B.char_inner h hx).mpr hlo)
    (smul_ne_zero hx.ne' (B.dir_ne r)))
  have ht := B.inward hf h.toRotor hx (hin (B.point r x) (subset_closure ((B.char_inner h hx).mpr hlo)))
  have he := B.determinant_diff g x R r
  have he' : B.growth g x r * B.angular g R r ≤ B.growth g R r * B.angular g x r :=
    sub_nonpos.mp (he.trans_le (mul_neg_of_pos_of_neg (sub_pos.mpr hlo) hd).le)
  have h₃ : B.growth f x r * B.angular g R r ≤ B.growth g R r * B.angular f x r := by
    apply le_of_mul_le_mul_right _ h₂
    nlinarith only [mul_le_mul_of_nonneg_right ht h₀.le,mul_le_mul_of_nonneg_right he' h₁.le]
  rw [slopeAt,div_mul_eq_mul_div,le_div_iff₀ h₀]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h₃ hR.le

theorem fraction_derivative_local (h : Guard g K) (hf : Rotor f) (hin : PartialTurn f g K)
    (hz : Trajectory f z) (ht : B.patch h z t) (hlo : affine (z t) ∈ inner K)
    (hpos : 0 < spin f (affine (z t))) (hd : Polar.D (B.F g) (B.u (affine (z t))) < 0) :
    DifferentiableAt ℝ (B.fraction h z) t ∧ deriv (B.fraction h z) t ≤ 0 := by
  let x := B.X (affine (z t))
  let r := B.u (affine (z t))
  let R := B.radius h r
  obtain ⟨h₁,h₂⟩ := B.rates hf hz ht.1 ht.2.1
  have h₂' := (B.rim_d h ht.2.2).comp t h₂
  have he : HasDerivAt (B.fraction h z)
      (((z t).2*(x*B.growth f x r)*R-x*(B.slopeAt h r*((z t).2*B.angular f x r)))/R^2) t :=
    h₁.div h₂' (B.pos h r).ne'
  refine ⟨he.differentiableAt,?_⟩
  rw [he.deriv]
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  have hh := B.compare_local h hf hin ht.2.1 ((B.inside h ht.2.1).mp hlo) ht.2.2
    ((B.coords ht.2.1.ne') ▸ hpos) hd
  have hh' : R*B.growth f x r ≤ B.slopeAt h r * B.angular f x r := hh
  nlinarith only [mul_le_mul_of_nonneg_left hh' (show 0 ≤ (z t).2*x from mul_nonneg ht.1.le ht.2.1.le)]

theorem no_saddle_end_local (h : Guard g K) (hf : Rotor f) (hin : PartialTurn f g K) (hfin : (zeros g).Finite)
    (hv : vel g B.e = 0) (hd : det g B.e < 0) (hk : B.e ∈ rim K)
    (hz : Trajectory f z) (hw : 0 < (z 0).2)
    (ht : ∀ᶠ t in atTop, affine (z t) ∈ inner K ∧ 0 < spin f (affine (z t)))
    (he : Tendsto (affine ∘ z) atTop (𝓝 B.e)) : False := by
  let x := B.X ∘ affine ∘ z
  let u := B.u ∘ affine ∘ z
  have h₀ : Tendsto x atTop (𝓝 1) := by
    rw [←B.x_mid]; exact (B.cont_x.tendsto _).comp he
  have h₁ : Tendsto u atTop (𝓝 0) := by
    rw [←B.u_mid]; exact (B.cont_u (by rw [B.x_mid]; norm_num)).tendsto.comp he
  have hp := h₀.eventually (eventually_gt_nhds (show (0:ℝ)<1 by norm_num))
  have hrot : ∀ᶠ t in atTop, 0 < deriv u t := by
    filter_upwards [ht,hp] with t ht hp
    change 0 < B.X (affine (z t)) at hp
    have hr : 0 < B.angular f (x t) (u t) :=
      B.positive hf _ _ (by dsimp only [x,u,comp_apply]; rw [←B.coords hp.ne']; exact ht.2)
    rw [(B.rates hf hz (hz.height_pos hw t) hp).2.deriv]
    exact mul_pos (hz.height_pos hw t) hr
  have hneg : ∀ᶠ t in atTop, u t < 0 := by
    obtain ⟨a,ha⟩ := eventually_atTop.mp hrot
    have hm : StrictMonoOn u (Ici a) := strictMonoOn_of_deriv_pos (convex_Ici a)
      (fun t ht => (differentiableAt_of_deriv_ne_zero (ha t ht).ne').continuousAt.continuousWithinAt)
      (fun t ht => ha t (interior_subset ht))
    filter_upwards [eventually_ge_atTop a] with t ht
    have he : a ≤ t+1 := ht.trans (lt_add_one _).le
    have he' : u (t+1) ≤ 0 := ge_of_tendsto h₁ ((eventually_gt_atTop (t+1)).mono
      fun s hs => (hm he (he.trans hs.le) hs).le)
    exact (hm ht he (lt_add_one _)).trans_le he'
  have hu : Tendsto u atTop (𝓝[<] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h₁,hneg⟩
  have hv' := hu.eventually (B.incoming h.toRotor hv hd)
  have ht' : ∀ᶠ t in atTop, B.fraction h z t < 1 ∧
      DifferentiableAt ℝ (B.fraction h z) t ∧ deriv (B.fraction h z) t ≤ 0 := by
    filter_upwards [ht,hp,hv',h₁.eventually (B.sparse h hfin),hu.eventually self_mem_nhdsWithin]
      with t ht hp hd hne hu'
    have hmv := (h.moving (B.mem h (u t))).resolve_right (hne (show u t < 0 from hu').ne)
    exact ⟨(div_lt_one (B.pos h _)).mpr ((B.inside h hp).mp ht.1),
      B.fraction_derivative_local h hf hin hz ⟨hz.height_pos hw t,hp,hmv⟩ ht.1 ht.2 hd⟩
  have hlim : Tendsto (B.fraction h z) atTop (𝓝 1) := by
    have he' := (B.continuous_radius h).continuousAt.tendsto.comp h₁
    rw [B.starts h hk] at he'
    have hg := h₀.div he' one_ne_zero
    rw [div_one] at hg
    exact hg
  obtain ⟨a,ha⟩ := eventually_atTop.mp ht'
  have hdec : AntitoneOn (B.fraction h z) (Ici a) :=
    antitoneOn_of_deriv_nonpos (convex_Ici a)
      (fun t ht => (ha t ht).2.1.continuousAt.continuousWithinAt)
      (fun t ht => (ha t (interior_subset ht)).2.1.differentiableWithinAt)
      (fun t ht => (ha t (interior_subset ht)).2.2)
  exact (ha a le_rfl).1.not_ge (le_of_tendsto hlim
    ((eventually_ge_atTop a).mono fun t ht => hdec (le_refl a) ht ht))

end Chambers.Wheel.Face


namespace Chambers.Wheel
variable {f g : Coeff} {K : Set Plane}

theorem Guard.excluded_local (h : Guard g K) (hf : Rotor f) (hu : f ∈ U) (hn : NoOrbit f)
    (hd : 0 < det f 0) (ht : 0 < tr f 0) (hin : PartialTurn f g K) (hfin : (zeros g).Finite)
    (he : ∀ p ∈ closure (inner K), vel f p = 0 → vel g p = 0)
    (hsad : ∀ p ∈ rim K, vel g p = 0 → det g p < 0) : False := by
  obtain ⟨z,hz,hsub,hpath⟩ := h.winds_within hf ⟨hf.base,hd,ht⟩ hin hfin
  obtain ⟨p,hp,hv,hlim⟩ := hz.stationary hu hn
  have hp' : p ≠ 0 := fun he => hz.outside (he ▸ hp)
  have hv' := he p (hsub hp) hv
  have hr := (h.closure_cases (hsub hp)).resolve_left fun hi => spin_move (h.positive hi hp') hv'
  let B : Face := ⟨p,hp'⟩
  exact B.no_saddle_end_local h hf hin hfin hv' (hsad p hr hv') hr hz.track hz.height hpath hlim

end Chambers.Wheel
