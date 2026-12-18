import SctJumpCrest261
import StrandFrame261

/-! Analytic saddle continuation in the
    indefinite normalized parameters. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump
open FourCycles Confinement

variable {v:Site} {m:Plane}
theorem model_analytic (h:0<v.1.1):AnalyticAt ℝ F v:=by
  apply ContDiffAt.analyticAt
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;>simp [F,Bautin.model,decode] <;>fun_prop (disch:=positivity)

theorem Crest.branch (h:Crest v m) (hw:Well (decode v)) :
    ∃ a:Site→Plane,AnalyticAt ℝ a v ∧ a v=m ∧ ∀ᶠ w in 𝓝 v,Crest w (a w):=by
  have hq:0<v.1.1:=hw.mode.2.2.1
  have hy:=h.pos hw
  let H(w:Site×ℝ):=(decode w.1).R w.2
  have hx:ContDiffAt ℝ ω (fun w:Site×ℝ=>(decode w.1).xNull w.2) (v,m.2):=by
    unfold Params.xNull decode;fun_prop (disch:=positivity)
  have hc:ContDiffAt ℝ ω H (v,m.2):=by unfold H Params.R Params.xNull decode;fun_prop (disch:=positivity)
  have hn:(ω:WithTop ℕ∞)≠0:=by simp
  have h₀:H (v,m.2)=0:=h.root hw
  have hi:(fderiv ℝ H (v,m.2) ∘L .inr ℝ Site ℝ).IsInvertible:=by
    have hd:HasDerivAt (fun t:ℝ=>(v,t)) (0,1) m.2:=(hasDerivAt_const m.2 v).prodMk (hasDerivAt_id' m.2)
    have he:=((hc.differentiableAt hn).hasFDerivAt.comp_hasDerivAt _ hd).unique (slope_deriv (decode v) hy.ne')
    have hh:fderiv ℝ H (v,m.2) (0,1)≠0:=he.trans_ne (h.rises hw).ne'
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hh),?_⟩
    ext;simp
  let y:=hc.implicitFunction hn hi
  have hv:y v=m.2:=hc.implicitFunction_apply_self hn hi
  have hs:AnalyticAt ℝ y v:=(hc.contDiffAt_implicitFunction hn hi).analyticAt
  let a(w:Site):=((decode w).xNull (y w),y w)
  have ha:AnalyticAt ℝ a v:=by
    rw [←hv] at hx
    exact (hx.analyticAt.comp (f:=fun w:Site=>(w,y w)) (x:=v) (analyticAt_id.prod hs)).prod hs
  have he:a v=m:=by simp only [a,hv];exact (h.form hw).symm
  have hb:det (F v) (a v)<0:=by rw [he];exact h.neg
  refine ⟨a,ha,he,?_⟩
  filter_upwards [hs.continuousAt.eventually_const_lt (hy.trans_eq hv.symm),hc.eventually_apply_implicitFunction hn hi,
    (((works hq).prodMk ha.continuousAt).eventually (Zeros.det_continuous.continuousAt.eventually_lt_const hb))] with w hy hh hd
  have he:(decode w).R (y w)=0:=hh.trans h₀
  have hs:(decode w).field.eval (a w)=0:=by unfold a;rw [Params.field_nullcline _ hy.ne',he];rfl
  exact ⟨(Ascend.evalu ..).symm.trans hs,hd⟩
end Chambers.Sct.Jump
