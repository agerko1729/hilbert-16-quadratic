import DuplexGraph261

/-! Transfer of the return multiplicity and the cubic sign
to the graph of the required intercept. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Two.Crest
open Ascend.Motion (col col_reg)
variable {D : Volume → ℝ} {J : Plane → ℝ} {z : Plane} {x t s : ℝ}
abbrev d2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (D : ℝ × E → ℝ) := radial (radial D)
abbrev d3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (D : ℝ × E → ℝ) := radial (d2 D)
theorem jet2 (h : AnalyticAt ℝ D (x,t,s)) :
    iteratedDeriv 2 (fun v => D (v,t,s)) x=d2 D (x,t,s) := by
  have hs : ContinuousAt (fun v : ℝ => (v,t,s)) x := by fun_prop
  have he : deriv (fun v => D (v,t,s)) =ᶠ[𝓝 x] fun v => radial D (v,t,s) := by
    filter_upwards [hs.eventually h.eventually_analyticAt] with v hv;exact (drv hv).deriv
  rw [show 2=1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one,he.deriv_eq]
  exact (drv (col_reg h _)).deriv
theorem jet3 (h : AnalyticAt ℝ D (x,t,s)) :
    iteratedDeriv 3 (fun v => D (v,t,s)) x=d3 D (x,t,s) := by
  have hs : ContinuousAt (fun v : ℝ => (v,t,s)) x := by fun_prop
  have he : iteratedDeriv 2 (fun v => D (v,t,s)) =ᶠ[𝓝 x] fun v => d2 D (v,t,s) := by
    filter_upwards [hs.eventually h.eventually_analyticAt] with v hv;exact jet2 hv
  rw [show 3=2+1 from rfl,iteratedDeriv_succ,he.deriv_eq]
  exact (drv (col_reg (col_reg h _) _)).deriv

theorem planar (hd : AnalyticAt ℝ D (lift J z)) (h : AnalyticAt ℝ J z) :
    HasDerivAt (fun v => D (lift J (v,z.2))) (radial D (lift J z)+radial J z*height D (lift J z)) z.1 := by
  have he := drv (hd.comp (lift_reg h))
  rw [along hd h] at he
  exact he

private theorem zero {g : Plane → ℝ} {d : ℝ} (h : ∀ᶠ u in 𝓝 z, g u=0)
    (hd : HasDerivAt (fun v => g (v,z.2)) d z.1) : d=0 := by
  have hs : ContinuousAt (fun v : ℝ => (v,z.2)) z.1 := by fun_prop
  have he : (fun v => g (v,z.2)) =ᶠ[𝓝 z.1] (fun _ => 0) := hs.eventually h
  rw [←hd.deriv,he.deriv_eq,deriv_const]

variable (G : Graph D x t s)
def second (D : Volume → ℝ) (J : Plane → ℝ) (z : Plane) :=
  d2 D (lift J z)+radial J z*height (radial D) (lift J z)+
  (d2 J z*height D (lift J z)+radial J z*(radial (height D) (lift J z)+radial J z*height (height D) (lift J z)))

theorem Graph.curvature : ∀ᶠ z in 𝓝 (x,t),second D G.J z=0 := by
  let H (u : Plane) := radial D (lift G.J u)+radial G.J u*height D (lift G.J u)
  have he : H =ᶠ[𝓝 (x,t)] fun _ => 0 := G.line.mono (fun _ hh => hh 1 0)
  have hr : AnalyticAt ℝ D (lift G.J (x,t)) := by rw [G.anchor];exact G.smooth
  filter_upwards [he.eventuallyEq_nhds,G.reg.eventually_analyticAt,
    (lift_reg G.reg).continuousAt.eventually hr.eventually_analyticAt] with z hz hJ hD
  apply zero (g:=H) hz
  exact (planar (col_reg hD _) hJ).add ((drv (col_reg hJ _)).mul (planar (col_reg hD _) hJ))

theorem Graph.third (h₁ : radial G.J (x,t)=0) (h₂ : d2 G.J (x,t)=0) :
    d2 D (x,t,s)=0 ∧ d3 D (x,t,s)+d3 G.J (x,t)*height D (x,t,s)=0 := by
  have he := G.curvature.self_of_nhds
  simp only [second,G.anchor,h₁,h₂,zero_mul,add_zero] at he
  refine ⟨he,?_⟩
  have hr : AnalyticAt ℝ D (lift G.J (x,t)) := by rw [G.anchor];exact G.smooth
  have hD : AnalyticAt ℝ (radial D) (lift G.J (x,t)) := col_reg hr _
  have hZ : AnalyticAt ℝ (height D) (lift G.J (x,t)) := col_reg hr _
  have hJ : AnalyticAt ℝ (radial G.J) (x,t) := col_reg G.reg _
  have hj : HasDerivAt (fun v => radial G.J (v,t)) 0 x := by
    rw [←h₂];exact drv hJ
  have hj' : HasDerivAt (fun v => d2 G.J (v,t)) (d3 G.J (x,t)) x := drv (col_reg hJ _)
  have hk : HasDerivAt (fun v => d2 D (lift G.J (v,t))) (d3 D (x,t,s)) x := by
    have ht := planar (D:=d2 D) (col_reg hD _) G.reg
    rw [G.anchor,h₁,zero_mul,add_zero] at ht;exact ht
  have hv := (hk.add (hj.mul (planar (D:=height (radial D)) (col_reg hD _) G.reg))).add
    ((hj'.mul (planar hZ G.reg)).add (hj.mul ((planar (D:=radial (height D)) (col_reg hZ _) G.reg).add
      (hj.mul (planar (D:=height (height D)) (col_reg hZ _) G.reg)))))
  have hz := zero G.curvature hv
  simpa only [G.anchor,h₁,h₂,zero_mul,add_zero,mul_zero,zero_add] using hz

theorem Graph.transfer (h : radial G.J (x,t)=0)
    (hd : iteratedDeriv 2 (fun v => D (v,t,s)) x=0 → iteratedDeriv 3 (fun v => D (v,t,s)) x<0) :
    d2 G.J (x,t)=0 → 0<d3 G.J (x,t) := by
  intro he
  obtain ⟨ha,hb⟩ := G.third h he
  rw [jet2 G.smooth,jet3 G.smooth] at hd
  exact pos_of_mul_pos_left (by linarith only [hd ha,hb]) G.high.le
end Chambers.Fence.Two.Crest