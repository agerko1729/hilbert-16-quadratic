import AscendBasinShove261

/-! Uniform upward motion of displacement around a
regular return, allowing the initial field to vary. -/
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Ascend.Basin.Shove
open FourCycles Confinement
abbrev Marked := Coeff × Plane
abbrev Key := Marked × ℝ
def data (z : Key × ℝ) := tippedData z.1.1.1 z.1.1.2 (z.2,z.1.2)
def gap (z : Key × ℝ) := Confinement.delta (tilted z.1.1.1 z.2) z.1.1.2 z.1.2

theorem smooth : ContDiff ℝ ω data := by
  have h : ContDiff ℝ ω (fun z : Key × ℝ => Flow.coefficients (tilted z.1.1.1 z.2)) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [Flow.coefficients,tilted,field,coeff] <;> fun_prop
  exact (h.prodMk (by fun_prop)).prodMk (by fun_prop)

@[simp] theorem rest (f : Coeff) : tilted f 0=field f := by simp [tilted]
theorem gap_eq : gap=rayDisp ∘ data := by
  funext z
  simp [gap,data,tippedData,rayDisp,Confinement.delta]

variable {f : Coeff} {m : Plane} {x L R : ℝ}

theorem valid (he : (field f).eval m=0) (hx : HasRay (field f) m x) :
    AnalyticAt ℝ gap (((f,m),x),0) ∧ ∀ᶠ z in 𝓝 (((f,m),x),(0:ℝ)),
      HasRay (tilted z.1.1.1 z.2) z.1.1.2 z.1.2 := by
  rw [←rest f] at he hx
  obtain ⟨ha,hh⟩ := hx.family he
  change AnalyticAt ℝ rayDisp (data (((f,m),x),0)) at ha
  change ∀ᶠ z in 𝓝 (data (((f,m),x),0)), HasRay (Flow.field z.1.1) z.1.2 z.2 at hh
  rw [gap_eq]
  refine ⟨ha.comp smooth.contDiffAt.analyticAt,?_⟩
  filter_upwards [smooth.continuous.continuousAt.eventually hh] with z hz
  simpa [data,tippedData] using hz

theorem band (he : (field f).eval m=0) (hx : ∀ x∈Icc L R,HasRay (field f) m x) :
    ∀ᶠ w in 𝓝 ((f,m),(0:ℝ)),∀ u∈Icc L R,HasRay (tilted w.1.1 w.2) w.1.2 u := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro u hu
  have ht : ContinuousAt (fun z : (Marked × ℝ) × ℝ => ((z.1.1,z.2),z.1.2)) (((f,m),0),u) := by fun_prop
  exact ht.eventually (valid he (hx u hu)).2

theorem gain (he : (field f).eval m=0) (hx : HasRay (field f) m x)
    (hp : 0<((field f).eval (launch m x)).2) (hz : rayReturn (field f) m x=x) :
    ∀ᶠ z in 𝓝 (((f,m),x),(0:ℝ)), 0<z.2 →
      Confinement.delta (field z.1.1.1) z.1.1.2 z.1.2<gap z := by
  have hh := (valid he hx).1
  rw [←rest f] at he hx hp hz
  have hd : 0<deriv (fun t => gap (((f,m),x),t)) 0 := tipped_increases hp he hx hz
  filter_upwards [strict_step hh hd] with z hz ht
  simpa [gap] using hz ht

end Chambers.Ascend.Basin.Shove