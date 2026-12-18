import StrandDome261

/-! Lift an increasing wall path into the
    open sector, retaining an arbitrarily
    small positive sign at each launch. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Fade
open FourCycles Confinement
variable {u v:Site} {a:Site→Plane} {f:Coeff} {x:ℝ}
open ChamberWeakWall (Wall)
variable {p:Params} {z:Space}
namespace Patch
open RootsChart (coeff cut Smooth cut_smooth)
variable (k:Peak v a) (hq:Quint v) {H:Signed (decode v).field (a v)} (s:Solve H)
def rise (X:ℝ) (z:Space) (t:ℝ):Space:=((z.1.1,z.1.2+X*t),z.2+t)
def step (X:ℝ) (w:Key×ℝ):Key:=(rise X w.1.1 w.2,w.1.2.1,gain w.1+w.2*rod w.1)
variable (X:ℝ)
@[simp] theorem begin_step (w:Key):step X (w,0)=w:=by simp [step,rise,gain]
theorem step_reg:ContDiff ℝ 1 (step X):=by unfold step rise rod gain;fun_prop
theorem step_tends:Tendsto (step X) (𝓝 (locus v,0)) (𝓝 (locus v)):=by
  simpa only [begin_step] using (step_reg X).continuous.tendsto (locus v,0)
theorem step_zero (t:ℝ):step X (locus v,t)=floor (rise X (axis v) t):=by
  simp [step,locus,rod,gain,floor]
theorem step_inside {w:Key} {t:ℝ} (hw:w∈Border) (ht:0<t):step X (w,t)∈Quarter:=
  ⟨hw.1,hw.2.1,add_pos_of_nonneg_of_pos hw.2.2.ge (mul_pos ht hw.1)⟩
theorem rise_tends:Tendsto (rise X (axis v)) (𝓝 0) (𝓝 (axis v)):=by
  have ht:Continuous (rise X (axis v)):=by unfold rise;fun_prop
  simpa [rise] using ht.tendsto (0:ℝ)
theorem rise_eq (h:Wall (decode v)) (t:ℝ):tower (rise X (axis v) t)=Route.walk h X t:=by
  unfold Route.walk recode ChamberWeakPath.curve tower rise paint
  simp only [add_zero];rfl
namespace Solve
def go:=s.map ∘ step X
@[simp] theorem begin (w:Key):s.go X (w,0)=s.map w:=by simp [go]
include k in
theorem smooth:ContDiffAt ℝ 1 (s.go X) (locus v,0):=by
  have h:ContDiffAt ℝ 1 s.map (step X (locus v,0)):=by rw [begin_step];exact s.map_reg k
  exact h.comp _ (step_reg X).contDiffAt
include k hq
theorem at_zero:s.go X (locus v,0)=v:=by rw [s.begin,s.base_map k hq]
theorem tends:Tendsto (s.go X) (𝓝 (locus v,0)) (𝓝 v):=(s.upto k hq).comp (step_tends X)
theorem moves (h:Wall (decode v)):(fun t=>s.go X (locus v,t)) =ᶠ[𝓝 0] Route.walk h X:=by
  filter_upwards [(rise_tends X).eventually (s.sheet_eq k hq)] with t ht
  rw [go,comp_apply,step_zero,ht,rise_eq X h]
end Solve

theorem growth {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G:E×ℝ→ℝ} {z:E}
    (h:ContDiffAt ℝ 1 G (z,0)) (hd:0<deriv (fun t=>G (z,t)) 0):
    ∀ᶠ u in 𝓝 (z,(0:ℝ)),0<u.2 → G (u.1,0)<G u:=by
  let C (w:E×ℝ):=fderiv ℝ G w (0,1)
  have hc:ContinuousAt C (z,0):=(h.continuousAt_fderiv (by decide)).clm_apply continuousAt_const
  have he (w:E×ℝ) (h:ContDiffAt ℝ 1 G w):deriv (fun t=>G (w.1,t)) w.2=C w:=
    ((h.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt w.2
      ((hasDerivAt_const _ w.1).prodMk (hasDerivAt_id' _))).deriv
  have hi:0<C (z,0):=hd.trans_eq (he _ h)
  have hh:∀ᶠ w in 𝓝 (z,(0:ℝ)),0<deriv (fun t=>G (w.1,t)) w.2:=by
    filter_upwards [hc.eventually_const_lt hi,h.eventually (by simp)] with w hc h using (he w h).symm ▸ hc
  obtain ⟨T,hT,hs⟩:=Ascend.Motion.duration hh
  filter_upwards [continuousAt_fst.eventually hs,continuousAt_snd.eventually_mem (Iio_mem_nhds hT)]
    with w hs ht ht'
  have ha:StrictMonoOn (fun t=>G (w.1,t)) (Icc 0 T):=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t hh=>(differentiableAt_of_deriv_ne_zero (hs t hh).ne').continuousAt.continuousWithinAt)
      (fun t hh=>hs t (interior_subset hh))
  exact ha ⟨le_rfl,hT.le⟩ ⟨ht'.le,ht.le⟩ ht'
end Patch
end Chambers.Sct.Jump.Fade
