import DuplexDrive261

/-! Parametrize every nearby fixed point by the launch radius
and the drive. The intercept is a single analytic graph. -/
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Fence.Two.Crest
open Ascend.Motion (col col_reg)
abbrev radial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (D : ℝ × E → ℝ) := col D (1,0)
abbrev height (D : Volume → ℝ) := col D (0,0,1)
def lift (J : Plane → ℝ) (z : Plane) : Volume := (z.1,z.2,J z)
def pack (u : Plane × ℝ) : Volume := (u.1.1,u.1.2,u.2)
variable {D : Volume → ℝ} {J : Plane → ℝ} {z : Plane} {x t s : ℝ}

theorem lift_reg (h : AnalyticAt ℝ J z) : AnalyticAt ℝ (lift J) z :=
  analyticAt_fst.prod (analyticAt_snd.prod h)

theorem along (hd : AnalyticAt ℝ D (lift J z)) (h : AnalyticAt ℝ J z) (a b : ℝ) :
    col (D ∘ lift J) (a,b) z = col D (a,b,0) (lift J z)+col J (a,b) z*height D (lift J z) := by
  have hc := (hasFDerivAt_fst (𝕜:=ℝ) (p:=z)).prodMk
    ((hasFDerivAt_snd (𝕜:=ℝ) (p:=z)).prodMk h.differentiableAt.hasFDerivAt)
  have hf := hd.differentiableAt.hasFDerivAt.comp z hc
  have hv : col (D ∘ lift J) (a,b) z=fderiv ℝ D (lift J z) (a,b,col J (a,b) z) :=
    congrArg (fun f : Plane →L[ℝ] ℝ => f (a,b)) hf.fderiv
  rw [hv,show ((a,b,col J (a,b) z):Volume)=(a,b,0)+col J (a,b) z • (0,0,1) by ext <;> simp,
    map_add,map_smul]
  rfl

structure Graph (D : Volume → ℝ) (x t s : ℝ) where
  J : Plane → ℝ
  here : J (x,t)=s
  reg : AnalyticAt ℝ J (x,t)
  vanishes : ∀ᶠ z in 𝓝 (x,t),D (lift J z)=0
  all : ∀ᶠ u in 𝓝 (x,t,s),D u=0 ↔ J (u.1,u.2.1)=u.2.2
  smooth : AnalyticAt ℝ D (x,t,s)
  high : 0<height D (x,t,s)

theorem graph (hd : AnalyticAt ℝ D (x,t,s)) (he : D (x,t,s)=0) (hh : 0<height D (x,t,s)) :
    Nonempty (Graph D x t s) := by
  have hs : AnalyticAt ℝ (D ∘ pack) ((x,t),s) :=
    hd.comp (f:=pack) (x:=((x,t),s)) (by apply ContDiffAt.analyticAt;unfold pack;fun_prop)
  have hu : HasDerivAt (fun u => D (x,t,u)) (height D (x,t,s)) s :=
    hd.differentiableAt.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s x).prodMk
      ((hasDerivAt_const s t).prodMk (hasDerivAt_id s)))
  obtain ⟨J,hJ,hr,hv,ha⟩ := implicit hs he (hu.deriv.trans_ne hh.ne')
  have hc : ContinuousAt (fun u : Volume => ((u.1,u.2.1),u.2.2)) (x,t,s) := by fun_prop
  exact ⟨⟨J,hJ,hr,hv,hc.eventually ha,hd,hh⟩⟩

variable (G : Graph D x t s)

theorem Graph.anchor : lift G.J (x,t)=(x,t,s) := by simp [lift,G.here]
theorem Graph.line : ∀ᶠ z in 𝓝 (x,t),∀ a b, col D (a,b,0) (lift G.J z)+col G.J (a,b) z*height D (lift G.J z)=0 := by
  have he : D ∘ lift G.J =ᶠ[𝓝 (x,t)] fun _ => 0 := G.vanishes
  have hr : AnalyticAt ℝ D (lift G.J (x,t)) := by rw [G.anchor];exact G.smooth
  filter_upwards [he.eventuallyEq_nhds,G.reg.eventually_analyticAt,
    (lift_reg G.reg).continuousAt.eventually hr.eventually_analyticAt] with z hz hJ hD a b
  rw [←along hD hJ a b,col,hz.fderiv_eq]
  simp

theorem Graph.special (h : radial D (x,t,s)=0) (hv : col D (0,1,0) (x,t,s)<0) :
    radial G.J (x,t)=0 ∧ 0<col G.J (0,1) (x,t) := by
  have hs := G.line.self_of_nhds
  rw [G.anchor] at hs
  have h₁ := hs 1 0
  change radial D (x,t,s)+radial G.J (x,t)*height D (x,t,s)=0 at h₁
  rw [h,zero_add,mul_eq_zero] at h₁
  exact ⟨h₁.resolve_right G.high.ne',pos_of_mul_pos_left (by linarith only [hs 0 1,hv]) G.high.le⟩

theorem Graph.loc : ∀ᶠ u in 𝓝 (x,t,s), D u=0 ↔ G.J (u.1,u.2.1)=u.2.2 := G.all
theorem Graph.critical : ∀ᶠ u in 𝓝 (x,t,s), D u=0 → (radial D u=0 ↔ radial G.J (u.1,u.2.1)=0) := by
  have hc : ContinuousAt (fun u : Volume => (u.1,u.2.1)) (x,t,s) := by fun_prop
  filter_upwards [G.all,hc.eventually G.line,
    (col_reg G.smooth _).continuousAt.eventually_ne G.high.ne'] with u hu hv hh hz
  have he := hv 1 0
  rw [show lift G.J (u.1,u.2.1)=u by simp [lift,hu.mp hz]] at he
  change radial D u+radial G.J (u.1,u.2.1)*height D u=0 at he
  constructor
  · intro hi;rw [hi,zero_add,mul_eq_zero] at he;exact he.resolve_right hh
  intro hi;simpa [hi] using he
end Chambers.Fence.Two.Crest