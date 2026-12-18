import AscendFlatPhys261

/-! Positive derivative of the zero-radius return with
respect to the margin above the trace sheet. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.FlatSheet.Mark
open FourCycles (Params)
open FourCycles.Confinement (Signed slope slope_deriv)
open Bautin (model)
variable {p : Params} (a : Mark p) (H : Signed (field (model p)) (vertex p))

def shift (p : Params) (t : ℝ) : V := ((axis p,0),t)
def heightY (t : ℝ) := (a.site (shift p t)).2.2

theorem y_base : a.heightY 0=p.A := by
  change (a.site (origin (axis p))).2.2=p.A
  rw [a.site_base];rfl

theorem y_reg : DifferentiableAt ℝ a.heightY 0 := by
  have hd : DifferentiableAt ℝ (shift p) 0 := by unfold shift;fun_prop
  have hh := ((a.args_reg.differentiableAt.comp 0 hd).fst.snd.snd)
  exact hh

theorem y_test : ∀ᶠ t in 𝓝 (0:ℝ), p.R (a.heightY t)= -t ∧
    tr (a.site (shift p t)).1 (a.site (shift p t)).2=p.h (a.heightY t) := by
  have ht : ContinuousAt (shift p) 0 := by unfold shift;fun_prop
  filter_upwards [ht.eventually a.at_mark] with t he
  let u := coords p (shift p t)
  have hz := axis_zero (larger_fit a.range (u:=u) a.range.pos)
    ((evalu (fit p u) (a.map u)).trans he)
  have hy : (fit p u).R (a.heightY t)=p.R (a.heightY t)+t := by
    unfold Params.R
    change p.q*p.xNull _^2+(1-p.A+_)*p.xNull _+p.C*_^2+p.e*_+(ceiling p p.A p.e+t)=_
    rw [a.focus.ceiling_eq]
    ring
  have hv : (fit p u).R (a.heightY t)=0 := hz.2.2.1
  exact ⟨by linarith only [hy,hv],(trace _ _).symm.trans hz.2.2.2.2⟩

theorem y_positive : 0<deriv a.heightY 0 := by
  have hA := a.range.pos
  have hz := (axis_zero a.range a.focus.zero).2.2.2.1
  have hpos := a.focus.positive
  rw [hz] at hpos
  have hs : slope p p.A<0 := neg_of_mul_pos_right hpos (neg_nonpos.mpr hA.le)
  have hh : HasDerivAt p.R (slope p p.A) (a.heightY 0) := by
    rw [a.y_base];exact slope_deriv p hA.ne'
  have hd := hh.comp 0 a.y_reg.hasDerivAt
  have he : p.R ∘ a.heightY =ᶠ[𝓝 0] (fun t => -t) := a.y_test.mono fun _ h => h.1
  have ht := hd.unique ((hasDerivAt_id' (0:ℝ)).fun_neg.congr_of_eventuallyEq he)
  exact pos_of_mul_neg_right (ht.trans_lt (by norm_num)) hs.le

theorem margin_positive : 0<M (a.gap H) (origin (axis p)) := by
  let T := fun t => Signed.timeOf H (a.args (shift p t))
  have hT : 0<T 0 := by
    change 0<Signed.timeOf H (a.args (origin (axis p)))
    rw [a.args_base,Signed.time_base]
    exact (focus_trace a.focus).Tpos
  have hd : DifferentiableAt ℝ (shift p) 0 := by unfold shift;fun_prop
  have htd : DifferentiableAt ℝ T 0 := by
    have hh := (Signed.time_analytic H).differentiableAt
    rw [←a.args_base] at hh
    exact (hh.comp _ a.args_reg.differentiableAt).comp 0 hd
  have hf : (fun t => a.gap H (shift p t)) =ᶠ[𝓝 0]
      (fun t => Real.exp ((a.heightY t-p.A)*((1+a.heightY t)/a.heightY t/2*T t))-1) := by
    filter_upwards [a.y_test,hd.continuousAt.eventually a.at_mark,
      (a.site_tends.comp hd.continuousAt.tendsto).eventually (Hopf.gap_zero H (focus_trace a.focus))]
      with t hh hz hg
    change Signed.gap H (Hopf.rad (a.site (shift p t)))=_
    simp only [Function.comp_apply] at hg
    rw [(hg hz).2,hh.2,Params.h]
    change Real.exp ((_ - _)*(1+_)/_/2*T t)-1=_
    ring_nf
  let g := fun t => (1+a.heightY t)/a.heightY t/2*T t
  have hg : 0<g 0 := by
    unfold g
    rw [a.y_base]
    have := a.range.pos
    positivity
  have hg' : DifferentiableAt ℝ g 0 := by
    have hy := a.y_reg
    have h₀ : a.heightY 0≠0 := by rw [a.y_base];exact a.range.pos.ne'
    unfold g;fun_prop
  have hh := ((((a.y_reg.hasDerivAt.sub_const p.A).fun_mul hg'.hasDerivAt).exp).sub_const 1)
  have hm := (hh.congr_of_eventuallyEq hf).deriv
  simp only [a.y_base,sub_self,zero_mul,add_zero,Real.exp_zero,one_mul] at hm
  change 0<dslope (fun t => a.gap H (shift p t)) 0 0
  rw [dslope_same,hm]
  exact mul_pos a.y_positive hg

end Chambers.Ascend.FlatSheet.Mark
