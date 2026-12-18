import WheelNext261

/-! Comparison on incoming rays of a saddle. If r and R are
two radii on one ray, the determinant giving the difference
of the logarithmic radial rates is (R-r) times the polar D.
Near the incoming side of a saddle it is negative. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel.Face
open Chambers.Affine
variable (B : Face) {f g : Coeff} {K : Set Plane} {z : ℝ → Space} {r x t : ℝ}

theorem incoming (h : Rotor g) (hv : vel g B.e = 0) (hd : det g B.e < 0) :
    ∀ᶠ r in 𝓝[<] (0:ℝ), Polar.D (B.F g) r < 0 := by
  have he : act B.N B.e = (1,1*0) := by rw [←B.mid,B.point_frame]
  have h₁ : vel (B.F g) (1,1*0) = 0 := by rw [←he,B.speed,hv,act_zero]
  have h₂ : det (B.F g) (1,1*0) < 0 := by
    have hs := ((B.push g).eigenvalues B.e).2
    rw [add_zero,he] at hs
    rwa [hs]
  obtain ⟨_,h₃,h₄⟩ := Polar.zero_data (B.base h) one_ne_zero h₁
  have h₅ : 0 < deriv (Polar.D (B.F g)) 0 := by
    rw [(Polar.deriv_D _ _).deriv]
    linarith only [h₄,h₂]
  exact (rising_sign h₅ h₃).2

theorem determinant_diff (f : Coeff) (x y r : ℝ) :
    B.growth f x r * B.angular f y r - B.growth f y r * B.angular f x r =
      (y-x)*Polar.D (B.F f) r := by
  unfold growth angular Polar.rate Polar.K Polar.H Polar.D
  ring

theorem compare (h : Guard g K) (hf : Rotor f) (hin : Inward f g) (hx : 0 < x)
    (hlo : x < B.radius h r) (hw : 0 < spin g (B.boundary h r))
    (hpos : 0 < spin f (B.point r x)) (hd : Polar.D (B.F g) r < 0) :
    B.radius h r * B.growth f x r ≤ B.slopeAt h r * B.angular f x r := by
  let R := B.radius h r
  have hR : 0 < R := B.pos h r
  have h₀ : 0 < B.angular g R r := B.positive h.toRotor _ _ hw
  have h₁ := B.positive hf _ _ hpos
  have h₂ := B.positive h.toRotor x r (h.positive ((B.char_inner h hx).mpr hlo)
    (smul_ne_zero hx.ne' (B.dir_ne r)))
  have ht := B.inward hf h.toRotor hx (hin (B.point r x))
  have he := B.determinant_diff g x R r
  have he' : B.growth g x r * B.angular g R r ≤ B.growth g R r * B.angular g x r :=
    sub_nonpos.mp (he.trans_le (mul_neg_of_pos_of_neg (sub_pos.mpr hlo) hd).le)
  have h₃ : B.growth f x r * B.angular g R r ≤ B.growth g R r * B.angular f x r := by
    apply le_of_mul_le_mul_right _ h₂
    nlinarith only [mul_le_mul_of_nonneg_right ht h₀.le,mul_le_mul_of_nonneg_right he' h₁.le]
  rw [slopeAt,div_mul_eq_mul_div,le_div_iff₀ h₀]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h₃ hR.le

def fraction (h : Guard g K) (z : ℝ → Space) (t : ℝ) :=
  B.X (affine (z t)) / B.radius h (B.u (affine (z t)))

theorem fraction_derivative (h : Guard g K) (hf : Rotor f) (hin : Inward f g)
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
  have hh := B.compare h hf hin ht.2.1 ((B.inside h ht.2.1).mp hlo) ht.2.2
    ((B.coords ht.2.1.ne') ▸ hpos) hd
  have hh' : R*B.growth f x r ≤ B.slopeAt h r * B.angular f x r := hh
  nlinarith only [mul_le_mul_of_nonneg_left hh' (show 0 ≤ (z t).2*x from mul_nonneg ht.1.le ht.2.1.le)]

theorem no_saddle_end (h : Guard g K) (hf : Rotor f) (hin : Inward f g) (hfin : (zeros g).Finite)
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
      B.fraction_derivative h hf hin hz ⟨hz.height_pos hw t,hp,hmv⟩ ht.1 ht.2 hd⟩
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
