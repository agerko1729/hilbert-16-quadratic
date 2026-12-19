import AscendValePoints261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Vale
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Motion
variable {p : Params} {m : Plane} {s r : ℝ}

open FourCycles.Confinement (Signed ZeroTrace LyapOrder)
open FourCycles.Confinement.Hopf (Half localNest)
open FourCycles.Focus.General (mode D4 D6 D8 F4 F6 F8 order)
open RootsChart
variable {a : Patch → Plane} {H : Signed (field (model p)) (vertex p)} {B : Half H}

open FourCycles.Confinement (turnTime origin)
def walk (p : Params) (t : ℝ) : Patch := (angle p,p.A,p.e,p.j-p.R (p.A+t))
def walkM (p : Params) (t : ℝ) : Plane := (p.xNull (p.A+t),p.A+t)
theorem walk_base (h : Mark p) : walk p 0=code p := by simp [walk,h.flat,angle,code,base]
theorem walk_start (h : Mark p) : walkM p 0=vertex p := by simp [walkM,h.anchor,vertex]
theorem walk_d (h : Mark p) : DifferentiableAt ℝ (walk p) 0 := by
  have ht : p.A+0≠0 := by simpa using h.toArea.pos.ne'
  unfold walk Params.R
  simp only [Params.xNull_eq]
  fun_prop
theorem walk_spec (h : Mark p) (ha : Pin p (vertex p) a) :
    ∀ᶠ t in 𝓝 (0:ℝ), let v:=input a (walk p t)
      vel v.1 v.2=0 ∧ tr v.1 v.2=t*((1+p.A+t)/(p.A+t)) := by
  have ht : p.A+0≠0 := by simpa using h.toArea.pos.ne'
  have hp : ContinuousAt (walkM p) 0 := by unfold walkM;simp only [Params.xNull_eq];fun_prop
  have hh := ((walk_d h).continuousAt.prodMk hp).tendsto
  simp only [walk_base h,walk_start h] at hh
  filter_upwards [hh.eventually ha.only, (continuousAt_const.add continuousAt_id).eventually_mem
    (Ioi_mem_nhds (show 0<p.A+0 by simpa using h.range.1))] with t hv ht
  change 0<p.A+t at ht
  let u:=form (walk p t)
  have he : u.field.eval (walkM p t)=0 := by
    change u.field.eval (u.xNull (p.A+t),p.A+t)=0
    rw [u.field_nullcline ht.ne']
    have hr : u.R (p.A+t)=0 := by
      simp only [u,walk,form,angle,Params.R,Params.xNull_eq,Params.t];ring
    rw [hr];rfl
  have hy := hv he
  simp only [input,hy]
  refine ⟨(evalu ..).symm.trans he,?_⟩
  have hi : u.saddleRange := h.range
  rw [←trace]
  change u.field.trace (walkM p t)=_
  rw [Params.mark_trace hi (show 0<(walkM p t).2 from ht) he]
  unfold Params.h
  change (p.A+t-p.A)*(1+(p.A+t))/(p.A+t)=_
  ring

theorem zero_pivot (h : Mark p) (ha : Pin p (vertex p) a) (B : Half H) :
    Pivot (fderiv ℝ (scoreJet B a) (code p)) 0 := by
  let q := input a ∘ walk p
  have ho : q 0=(model p,vertex p) := by simp [q,walk_base h,input_base ha]
  have hd := (input_reg h.toArea.toIndex ha).differentiableAt
  rw [←walk_base h] at hd
  have hq : DifferentiableAt ℝ q 0 := hd.comp 0 (walk_d h)
  let T := fun t => Signed.timeOf H (Hopf.rad (q t))
  have hT : T 0=turnTime (field (model p)) (vertex p) := by unfold T;rw [ho];exact Signed.time_base _
  have ht : DifferentiableAt ℝ T 0 := by
    have hb : DifferentiableAt ℝ (fun w => Hopf.rad (q w)) 0 :=
      ((Hopf.data_smooth.contDiffAt.analyticAt.differentiableAt.comp _ hq).prodMk (differentiableAt_const 0))
    have hp := (Signed.time_analytic H).differentiableAt
    rw [show origin (field (model p)) (vertex p)=Hopf.rad (q 0) by rw [ho];rfl] at hp
    exact hp.comp (f:=fun w => Hopf.rad (q w)) 0 hb
  let V := fun t => (1+p.A+t)/(p.A+t)/2*T t
  have hp := h.toArea.pos
  have hv : DifferentiableAt ℝ V 0 := by unfold V;fun_prop (disch:=positivity)
  have hn : 0<V 0 := by unfold V;rw [hT];have := (point_trace h).Tpos;positivity
  have he : (fun t=>scoreJet B a (walk p t) 0) =ᶠ[𝓝 0] fun t => Real.exp (t*V t)-1 := by
    have hh := hq.continuousAt.tendsto;rw [ho] at hh
    filter_upwards [hh.eventually (Hopf.gap_zero H (point_trace h)),walk_spec h ha] with t ht hw
    change Hopf.chart B 3 (q t,0) (0:Fin 3)=_
    have hz : vel (q t).1 (q t).2=0 := hw.1
    rw [Hopf.chart_coeff,Hopf.guide_self hz,Fin.val_zero,mul_zero]
    change Signed.gap H (Hopf.rad (q t))=_
    rw [(ht hz).2,show tr (q t).1 (q t).2 = _ from hw.2]
    unfold V T;congr 2;ring
  have hh : HasDerivAt (fun t=>Real.exp (t*V t)-1) (V 0) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).fun_mul hv.hasDerivAt).exp.sub_const 1)
  exact pivot_of_curve (target_diff h ha B) (walk_d h) (walk_base h) hn.ne'
    (hh.congr_of_eventuallyEq he) (fun _ hi => (not_lt_of_ge (Fin.zero_le _) hi).elim)

end Chambers.Ascend.Basin.Vale
