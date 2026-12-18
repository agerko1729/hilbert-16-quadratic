import Area261

/-! Liouville's formula for an actual orbit and construction of the
transverse Jacobi field when the integral vanishes. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Return
open Lyap
variable {f : Coeff} {z : ℝ → Space}

def growth (f : Coeff) (z : ℝ → Space) (t : ℝ) := Real.exp (duration (divS f ∘ z) t)

theorem growth_pos (f : Coeff) (z : ℝ → Space) (t : ℝ) : 0 < growth f z t := Real.exp_pos _

theorem growth_zero (f : Coeff) (z : ℝ → Space) : growth f z 0 = 1 := by simp [growth,duration]

theorem growth_deriv (hz : Trajectory f z) (t : ℝ) :
    HasDerivAt (growth f z) (divS f (z t) * growth f z t) t := by
  have hd := (duration_deriv ((smooth_divS f).comp hz.cont) t).exp
  rw [mul_comm]
  exact hd

theorem area_solution (hz : Trajectory f z) {v : ℝ → Space}
    (hv : ∀ t, HasDerivAt v (fderiv ℝ (compact f) (z t) (v t)) t) (t : ℝ) :
    area f (z t) (v t) = growth f z t * area f (z 0) (v 0) := by
  let g (s) := area f (z s) (v s) / growth f z s
  have hd (s : ℝ) : HasDerivAt g 0 s := by
    have h := (normal_rate (hz.ode s) (hv s)).div (growth_deriv hz s) (growth_pos _ _ _).ne'
    convert! h using 1
    ring
  have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  dsimp only [g] at he
  rw [growth_zero,div_one,div_eq_iff (growth_pos _ _ _).ne'] at he
  rw [he,mul_comm]

theorem of_neutral (h : neutral f) :
    ∃ (z : ℝ → Space) (T : ℝ), ClosedOrbit f z T ∧ growth f z T = 1 := by
  obtain ⟨z,T,hz,v,hv,ht,hn,c,he⟩ := h
  have hn' : area f (z 0) (v 0) ≠ 0 := fun he =>
    hn _ (area_kernel f (hz.mem 0) (ht 0) (hz.moving 0) he)
  have he' : z T = z 0 := by simpa using hz.periodic 0
  have hp := area_solution hz.toTrajectory hv T
  rw [he',he,area_add,area_smul,area_flow,mul_zero,add_zero] at hp
  refine ⟨z,T,hz,?_⟩
  exact mul_right_cancel₀ hn' (hp.symm.trans (one_mul _).symm)

/-- A candidate variation, specified up to reparametrizing the orbit. -/
def variation (f : Coeff) (z : ℝ → Space) (t : ℝ) : Space :=
  (growth f z t / dot (compact f (z t)) (compact f (z t))) • cross (z t) (compact f (z t))

theorem variation_area (hz : Trajectory f z) (t : ℝ) :
    area f (z t) (variation f z t) = growth f z t := by
  rw [variation,area_smul,area_cross f (hz.mem t),div_mul_cancel₀ _ (dot_pos (hz.moving t)).ne']

theorem variation_dot (f : Coeff) (z : ℝ → Space) (t : ℝ) :
    dot (z t) (variation f z t) = 0 := by
  unfold variation
  generalize growth f z t / dot (compact f (z t)) (compact f (z t)) = r
  simp [dot,cross]
  ring

def drive (f : Coeff) (z : ℝ → Space) (t : ℝ) : Space :=
  let p := z t
  let u := compact f p
  let u' := compactD f p u
  let a := growth f z t
  let s := dot u u
  (a/s) • (cross u u + cross p u') +
    ((divS f p * a*s - a*(dot u' u + dot u u'))/s^2) • cross p u

theorem variation_rate (hz : Trajectory f z) (t : ℝ) :
    HasDerivAt (variation f z) (drive f z t) t := by
  have hd := hz.ode t
  have hh := compact_rate f hd
  have hs := dot_rate hh hh
  have h := (growth_deriv hz t).div hs (dot_pos (hz.moving t)).ne'
  exact h.smul (cross_rate hd hh)

theorem tangent_D (f : Coeff) (p v : Space) (hp : p ∈ disk) (h : dot p v = 0) :
    dot (compact f p) v + dot p (compactD f p v) = 0 := by
  have hu := unit_dot hp
  simp [compact,compactD,dot] at h hu ⊢
  linear_combination (norm := (simp only [radD]; ring)) -2*radial f p*h - radD f p v*hu

def slip (f : Coeff) (z : ℝ → Space) (t : ℝ) : Space :=
  drive f z t - compactD f (z t) (variation f z t)

theorem slip_tangent (hz : Trajectory f z) (t : ℝ) : dot (z t) (slip f z t) = 0 := by
  have ht := tangent_D f (z t) (variation f z t) (hz.mem t) (variation_dot f z t)
  have hr := dot_rate (hz.ode t) (variation_rate hz t)
  simp only [variation_dot] at hr
  have he := hr.unique (hasDerivAt_const t (0:ℝ))
  have h' (p a b : Space) : dot p (a-b) = dot p a-dot p b := by simp [dot]; ring
  rw [slip,h']
  linarith only [ht,he]

theorem slip_area (hz : Trajectory f z) (t : ℝ) : area f (z t) (slip f z t) = 0 := by
  have hr := area_rate (hz.ode t) (variation_rate hz t)
  simp only [variation_area hz] at hr
  have he := hr.unique (growth_deriv hz t)
  unfold slip
  linarith only [he]

def drift (f : Coeff) (z : ℝ → Space) (t : ℝ) : ℝ :=
  dot (compact f (z t)) (slip f z t) / dot (compact f (z t)) (compact f (z t))

theorem slip_eq (hz : Trajectory f z) (t : ℝ) :
    slip f z t = drift f z t • compact f (z t) :=
  area_kernel f (hz.mem t) (slip_tangent hz t) (hz.moving t) (slip_area hz t)


private theorem c_dot {u v : ℝ → Space} (h : Continuous u) (g : Continuous v) :
    Continuous (fun t => dot (u t) (v t)) := by unfold dot; fun_prop

private theorem c_cross {u v : ℝ → Space} (h : Continuous u) (g : Continuous v) :
    Continuous (fun t => cross (u t) (v t)) := by unfold cross; fun_prop

private theorem c_J {p u : ℝ → Space} (h : Continuous p) (g : Continuous u) (f : Coeff) :
    Continuous (fun t => compactD f (p t) (u t)) := by
  unfold compactD radial radD homD hom
  fun_prop

theorem continuous_drift (hz : Trajectory f z) : Continuous (drift f z) := by
  let u := fun t => compact f (z t)
  have hu : Continuous u :=
    continuous_iff_continuousAt.mpr fun t => (compact_rate f (hz.ode t)).continuousAt
  have hV : Continuous (variation f z) :=
    continuous_iff_continuousAt.mpr fun t => (variation_rate hz t).continuousAt
  have ha : Continuous (growth f z) :=
    continuous_iff_continuousAt.mpr fun t => (growth_deriv hz t).continuousAt
  have hu' := c_J hz.cont hu f
  have hs := c_dot hu hu
  have hn (t : ℝ) : dot (u t) (u t) ≠ 0 := (dot_pos (hz.moving t)).ne'
  have ha' := ((smooth_divS f).comp hz.cont).mul ha
  have hs' := (c_dot hu' hu).add (c_dot hu hu')
  have hr := ((ha'.mul hs).sub (ha.mul hs')).div (hs.pow 2) (fun t => pow_ne_zero _ (hn t))
  have hD : Continuous (drive f z) := ((ha.div hs hn).smul
    ((c_cross hu hu).add (c_cross hz.cont hu'))).add (hr.smul (c_cross hz.cont hu))
  exact (c_dot hu (hD.sub (c_J hz.cont hV f))).div hs hn

def jacobi (f : Coeff) (z : ℝ → Space) (t : ℝ) : Space :=
  variation f z t - duration (drift f z) t • compact f (z t)

theorem jacobi_rate (hz : Trajectory f z) (t : ℝ) :
    HasDerivAt (jacobi f z) (fderiv ℝ (compact f) (z t) (jacobi f z t)) t := by
  have hh := (variation_rate hz t).sub
    ((duration_deriv (continuous_drift hz) t).smul (compact_rate f (hz.ode t)))
  convert! hh using 1
  rw [jacobi,map_sub,map_smul,derivative_compact,derivative_compact,← slip_eq hz t,slip]
  abel

theorem jacobi_dot (hz : Trajectory f z) (t : ℝ) : dot (z t) (jacobi f z t) = 0 := by
  have hd (a b c : Space) (r : ℝ) : dot a (b-r • c) = dot a b - r*dot a c := by
    simp [dot]; ring
  simp [jacobi,hd,tangent_compact _ _ (hz.mem t),variation_dot]

theorem jacobi_zero (f : Coeff) (z : ℝ → Space) : jacobi f z 0 = variation f z 0 := by
  simp [jacobi,duration]

theorem to_neutral {T : ℝ} (h : ClosedOrbit f z T) (he : growth f z T = 1) : neutral f := by
  refine ⟨z,T,h,jacobi f z,jacobi_rate h.toTrajectory,jacobi_dot h.toTrajectory,?_,?_⟩
  · intro r he
    rw [jacobi_zero] at he
    have ha := variation_area h.toTrajectory 0
    rw [he,area_smul,area_flow,mul_zero,growth_zero] at ha
    exact zero_ne_one ha
  · have ht : z T = z 0 := by simpa using h.periodic 0
    have hv : variation f z T = variation f z 0 := by simp [variation,ht,he,growth_zero]
    refine ⟨-duration (drift f z) T,?_⟩
    rw [jacobi_zero,jacobi,hv,ht,neg_smul,sub_eq_add_neg]

theorem neutral_iff_divS (f : Coeff) : neutral f ↔
    ∃ (z : ℝ → Space) (T : ℝ), ClosedOrbit f z T ∧ duration (divS f ∘ z) T = 0 := by
  constructor
  · intro hn
    obtain ⟨z,T,hz,hg⟩ := of_neutral hn
    exact ⟨z,T,hz,Real.exp_injective (hg.trans Real.exp_zero.symm)⟩
  · rintro ⟨z,T,hz,hg⟩
    exact to_neutral hz (by simp [growth,hg])

end Chambers.Return
