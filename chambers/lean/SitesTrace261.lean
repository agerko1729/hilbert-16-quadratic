import Split261

/-! At radius zero the zoom equation is linear. Removing the scalar
part of the derivative gives a harmonic oscillator. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hopf
open FourCycles.Confinement (ZeroTrace Signed zoom spin origin)
open FourCycles.Focus.General (frame)
variable {f : Coeff} {p : Plane}

def drift (f : Coeff) (p : Plane) (u : ℝ) : Coeff :=
  ![f 0-u*p.1,f 1+u,f 2,f 3,f 4,f 5,f 6-u*p.2,f 7,f 8+u,f 9,f 10,f 11]

theorem drift_smooth (f : Coeff) (p : Plane) : ContDiff ℝ ω (drift f p) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [drift] <;> fun_prop

theorem drift_start (f : Coeff) (p : Plane) : drift f p 0=f := by
  ext i; fin_cases i <;> simp [drift]

theorem drift_zero (f : Coeff) (p : Plane) (u : ℝ) : vel (drift f p u) p=vel f p := by
  ext <;> simp [drift,vel,hom] <;> ring

theorem drift_tr (f : Coeff) (p : Plane) (u : ℝ) : tr (drift f p u) p=tr f p + 2*u := by
  simp [drift,tr]; ring

theorem undo (f : Coeff) (p : Plane) (u : ℝ) : drift (drift f p (-u)) p u = f := by
  ext i; fin_cases i <;> simp [drift]

theorem oscillatory (w : Mark) (hh : (field w.1).trace w.2 ^ 2 < 4*(field w.1).det w.2) :
    ZeroTrace (field (drift w.1 w.2 (-(tr w.1 w.2/2)))) w.2 := by
  refine zeroTrace ?_ ?_
  · rw [drift_tr]; ring
  rw [field_trace,field_det] at hh
  have he : det (drift w.1 w.2 (-(tr w.1 w.2/2))) w.2 = det w.1 w.2 - (tr w.1 w.2)^2/4 := by
    simp [det,tr,drift]; ring
  rw [he]; linarith

theorem drift_linear (f : Coeff) (p z : Plane) (u k : ℝ) :
    (zoom (field (drift f p u)) p 0).eval (k • z) =
      k • (zoom (field f) p 0).eval z + (k*u) • z := by
  rw [FourCycles.Confinement.zoom_zero,FourCycles.Confinement.zoom_zero]
  ext <;> simp [field,drift,FourCycles.Retention.jac,FourCycles.Poly.dx,FourCycles.Poly.dy] <;> ring

theorem drift_path (h : ZeroTrace (field f) p) (u : ℝ) :
    (zoom (field (drift f p u)) p 0).Solution (fun t => Real.exp (u*t) • spin (field f) p (1,0) t) := by
  intro t
  rw [drift_linear]
  convert! (((hasDerivAt_id' t).const_mul u).exp.smul (h.ode (1,0) t)) using 1; simp

theorem drift_end (h : ZeroTrace (field f) p) (u T : ℝ) (hT : 0<T)
    (v : ℝ → Plane) (he : v 0=(1,0)) (hv : (zoom (field (drift f p u)) p 0).ArcODE v 0 T)
    (hh : v T ∈ FourCycles.Rotation.ray) : (v T).1 = Real.exp (u*T) := by
  have hr := FourCycles.Field.segment_unique hv (fun s _ => drift_path h u s) (by simp [he])
    (right_mem_Icc.mpr hT.le)
  let x := spin (field f) p (1,0) T
  have hx : v T = Real.exp (u*T) • x := hr
  obtain ⟨h₁,h₂⟩ := hh
  rw [hx] at h₁ h₂
  have hpos : 0 < x.1 := pos_of_mul_pos_right h₁ (Real.exp_pos _).le
  have hzero : x.2 = 0 := (mul_eq_zero.mp h₂).resolve_left (Real.exp_ne_zero _)
  have hc := FourCycles.Focus.General.circle h T
  change (x.1+_*x.2)^2+(_*x.2)^2=1 at hc
  simp only [hzero,mul_zero,add_zero,zero_pow (by decide : (2:ℕ)≠0)] at hc
  have hone : x.1=1 := by nlinarith
  simp [hx,hone]

def rad (w : Mark) := ((FourCycles.Flow.coefficients (field w.1),w.2),(0:ℝ))

theorem rad_cont : Continuous rad := params.prodMk continuous_const

theorem gap_zero (H : Signed (field f) p) (h : ZeroTrace (field f) p) :
    ∀ᶠ w in 𝓝 (f,p), vel w.1 w.2=0 →
      0 < Signed.timeOf H (rad w) ∧ Signed.gap H (rad w) = Real.exp (tr w.1 w.2/2 * Signed.timeOf H (rad w)) - 1 := by
  filter_upwards [(rad_cont.tendsto (f,p)).eventually (Signed.nearby H h),
    (params.tendsto (f,p)).eventually (FourCycles.Confinement.Hopf.near_good h)] with w hw hg hz
  have hgood := hg ((field_eval _ _).trans hz)
  have hh := oscillatory w hgood.2
  have he := drift_end hh (tr w.1 w.2/2) _ hw.1 (Signed.path H (rad w)) hw.2.2.2.1
  rw [undo] at he
  exact ⟨hw.1,congrArg (· - 1) (he hw.2.2.2.2 hw.2.2.1)⟩

end Chambers.Hopf
