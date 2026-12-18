import AscendDuetGuide261

/-! The same pressure at zero radius, using the divided return. -/
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Ascend.Duets.Guide
open FourCycles (Params)
open FourCycles.Confinement (Signed slope slope_deriv ZeroTrace)
open Bautin (model)
variable {p : Params} {m : Plane} {t : ℝ} (a : Guide p t m)
  (H : Signed (field (model (move p t))) m)

def site (s : ℝ) : Coeff × Plane := (model (move p s),a.a s)
def args (z : Plane) := (Chambers.Hopf.data (a.site z.2),z.1)
def scaled (z : Plane) := Signed.gap H (a.args z)
def altitude (s : ℝ) := (a.a s).2

theorem site_tends : Tendsto a.site (𝓝 t) (𝓝 (model (move p t),m)) := by
  unfold site
  simpa only [a.anchor] using ((move_cont p).continuousAt.prodMk a.smooth.continuousAt).tendsto

theorem args_base : a.args (0,t)=FourCycles.Confinement.origin (field (model (move p t))) m := by
  simp only [args,site,a.anchor];rfl

theorem args_reg : AnalyticAt ℝ a.args (0,t) := by
  have hc : ContDiff ℝ ω (fun s=>FourCycles.Flow.coefficients (move p s).field) := by
    simpa only [Function.comp_def,lane] using (fit_reg p).comp (analytic p)
  exact ((hc.contDiffAt.analyticAt.prod a.smooth).comp (analyticAt_snd (p:=((0:ℝ),t)))).prod analyticAt_fst

theorem smooth_gap : AnalyticAt ℝ (a.scaled H) (0,t) := by
  have hv := Signed.gap_analytic H
  rw [←a.args_base] at hv
  exact hv.comp a.args_reg

theorem physical : ∀ᶠz in 𝓝 (0,t),0<z.1 → a.Z z=z.1*a.scaled H z := by
  have ht := a.args_reg.continuousAt.tendsto
  rw [a.args_base] at ht
  filter_upwards [ht.eventually (Signed.physical H),continuousAt_snd.eventually a.zeros] with z hh he hr
  simp only [args,site,Chambers.Hopf.data,model_field,FourCycles.Flow.field_coefficients] at hh
  simpa only [Z,scaled,args,site,Chambers.Hopf.data,model_field,D,FourCycles.Confinement.delta] using hh hr he.1

theorem vertical_rate (hw : Well (move p t) m) (hp : 0<rise p) : 0<deriv a.altitude t := by
  let v := move p t
  have hy : a.altitude t=m.2 := congrArg Prod.snd a.anchor
  have hs : slope v m.2<0 := by
    have hg := hw.positive
    rw [(axis_zero hw.region hw.zero).2.2.2.1] at hg
    exact neg_of_mul_pos_right hg (neg_nonpos.mpr hw.upper.le)
  have hh : HasDerivAt v.R (slope v m.2) (a.altitude t) := by
    rw [hy];exact slope_deriv _ hw.upper.ne'
  have hy' : DifferentiableAt ℝ a.altitude t := a.smooth.differentiableAt.snd
  have hd := hh.comp t hy'.hasDerivAt
  have he : v.R ∘ a.altitude =ᶠ[𝓝 t] (fun s => (t-s)*rise p*a.altitude s) := by
    filter_upwards [a.zeros] with z hz
    have hw' : LargerSide (move p z) := by
      have hr := hw.region
      rw [move_eq] at hr ⊢
      exact ⟨hr.pos,hr.left,hr.right,hr.contrast,hr.theta⟩
    have hg := (axis_zero hw' hz.1).2.2.1
    change (move p z).R (a.altitude z)=0 at hg
    simp only [move,FourCycles.One.Stable.Drive.shifted_R,eval_tilt] at hg
    unfold Function.comp v move
    rw [FourCycles.One.Stable.Drive.shifted_R,eval_tilt]
    linarith only [hg]
  have hg := ((hasDerivAt_id' t).const_sub t).mul_const (rise p)
  have hb := hd.unique ((hg.mul hy'.hasDerivAt).congr_of_eventuallyEq he)
  simp only [neg_mul,one_mul,hy,sub_self,zero_mul,add_zero] at hb
  exact pos_of_mul_neg_right (hb.trans_lt (neg_neg_of_pos (mul_pos hp hw.upper))) hs.le

theorem zero_rate (hw : Well (move p t) m) (hp : 0<rise p) (ht : (move p t).field.trace m=0) :
    0<deriv (fun s=>a.scaled H (0,s)) t := by
  let h := Chambers.Hopf.zeroTrace ((trace _ _).symm.trans ht) ((determinant _ _).symm.trans_gt hw.positive)
  let T := fun s => Signed.timeOf H (a.args (0,s))
  have hT : 0<T t := by
    unfold T
    rw [a.args_base,Signed.time_base]
    exact h.Tpos
  have ht' : m.2=p.A := by
    rw [Params.mark_trace hw.region.hp hw.upper hw.zero,Params.h,div_eq_zero_iff] at ht
    exact sub_eq_zero.mp ((mul_eq_zero.mp (ht.resolve_right hw.upper.ne')).resolve_right (by linarith [hw.upper]))
  have hy : a.altitude t=p.A := (congrArg Prod.snd a.anchor).trans ht'
  have hA : 0<p.A := hw.region.pos
  have hd : DifferentiableAt ℝ (fun s:ℝ => ((0:ℝ),s)) t := by fun_prop
  have htd : DifferentiableAt ℝ T t := by
    have hh := (Signed.time_analytic H).differentiableAt
    rw [←a.args_base] at hh
    exact (hh.comp _ a.args_reg.differentiableAt).comp t hd
  let g := fun s => (1+a.altitude s)/a.altitude s/2*T s
  have hf : (fun s => a.scaled H (0,s)) =ᶠ[𝓝 t] (fun s => Real.exp ((a.altitude s-p.A)*g s)-1) := by
    filter_upwards [a.zeros,a.site_tends.eventually (Chambers.Hopf.gap_zero H h)] with s hz hg
    change Signed.gap H (Chambers.Hopf.rad (a.site s))=_
    rw [(hg ((evalu _ _).symm.trans hz.1)).2]
    change Real.exp (tr (model (move p s)) (a.a s)/2*T s)-1=_
    rw [←trace,Params.mark_trace (p:=move p s) hw.region.hp hz.2 hz.1,Params.h]
    change Real.exp ((a.altitude s-p.A)*(1+a.altitude s)/a.altitude s/2*T s)-1=_
    unfold g;ring_nf
  have hg : 0<g t := by unfold g;rw [hy];positivity
  have hu : DifferentiableAt ℝ a.altitude t := a.smooth.differentiableAt.snd
  have hg' : DifferentiableAt ℝ g t := by
    have h₀ : a.altitude t≠0 := by rw [hy];exact hA.ne'
    unfold g;fun_prop
  have hh := ((((hu.hasDerivAt.sub_const p.A).fun_mul hg'.hasDerivAt).exp).sub_const 1)
  have hm := (hh.congr_of_eventuallyEq hf).deriv
  simp only [hy,sub_self,zero_mul,add_zero,Real.exp_zero,one_mul] at hm
  rw [hm]
  exact mul_pos (a.vertical_rate hw hp) hg

theorem zero_rising (hw : Well (move p t) m) (hp : 0<rise p) (ht : (move p t).field.trace m=0) :
    ∀ᶠz in 𝓝 ((0:ℝ),t),0<z.1 → z.2<t → a.Z z<a.Z (z.1,t) := by
  obtain ⟨H⟩ := (Chambers.Hopf.zeroTrace ((trace _ _).symm.trans ht)
    ((determinant _ _).symm.trans_gt hw.positive)).sectionFlow
  filter_upwards [vertical (a.smooth_gap H) (a.zero_rate H hw hp ht),a.physical H,
    (continuousAt_fst.prodMk continuousAt_const).eventually (a.physical H)] with z hz hu hv hr ht
  rw [hu hr,hv hr]
  exact mul_lt_mul_of_pos_left (hz ht) hr

end Chambers.Ascend.Duets.Guide
