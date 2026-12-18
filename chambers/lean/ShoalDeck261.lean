import ShoalRoute261

/-! Analytic continuation of the upper saddle and its two branches. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
variable {p:Params}
theorem North.branch (h:North v m) (hw:High (decode v)) :
    ∃ a:Site→Plane,AnalyticAt ℝ a v ∧ a v=m ∧ ∀ᶠ w in 𝓝 v,North w (a w):=by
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
  exact ⟨⟨(Ascend.evalu ..).symm.trans hs,hd⟩,hy⟩
theorem North.curve (h:North v m) (hw:High (decode v)) (hh:Curl v m):
    Nonempty (ChamberHomoclinic.Path (decode v) m.2):=by
  obtain ⟨z,hz,hm,h₁,h₂⟩:=hh
  exact ⟨⟨h.above hw,h.root hw,z,hz,hm,by rwa [←h.form hw],by rwa [←h.form hw]⟩⟩
theorem Bed.general (h:Bed f u) (hv:v∈shell f u):ChamberLoopMass.General (decode v):=by
  have hg:=h.well hv
  have hA:2≤(decode v).A:=(h.skeleton hv).2.2
  have ht:=h.excess hv
  exact ⟨hg.bound.1.1,hg.bound.1.2.1,hg.bound.2.1,hg.mode.2.1,hg.bound.2.2.1,
    (mul_le_mul_of_nonneg_right (by linarith) hg.bound.1.2.2.2.le).trans_lt ht,ht⟩
theorem Bed.knot (h:Bed f u) (hv:v∈shell f u) (he:circuit (F v)) :
    ∃ m,North v m ∧ ∃ c:Knot v,(decode v).A+c.h=m.2 ∧ ChamberSingleLoop.Result c:=by
  have hw:=h.well hv
  obtain ⟨m,hm,hh⟩:=hw.curl he
  obtain ⟨z⟩:=hm.curve hw hh
  obtain ⟨c,_,hc,_,hk,_⟩:=ChamberSingleLoop.general (h.general hv) z
  exact ⟨m,hm,c,hc,hk⟩

variable {j:ℝ}
structure Deck (v:Site) (a:Site→Plane) (c:Knot v):Prop where
  well:High (decode v)
  smooth:AnalyticAt ℝ a v
  solve:∀ᶠ w in 𝓝 v,North w (a w)
  high:(decode v).A+c.h=(a v).2

theorem deck (h:North v m) (hw:High (decode v)) (hc:(decode v).A+c.h=m.2) : ∃ a,Deck v a c:=by
  obtain ⟨a,ha,he,hs⟩:=h.branch hw
  exact ⟨a,hw,ha,hs,by rwa [he]⟩
variable (h:Deck v a c)
include h
theorem Deck.good (hj:j^2=1):Strand.Good (Strand.mat (Wire.chart a j v)):=by
  have hx:=h.solve.self_of_nhds
  have hy:0<(a v).2:=hx.pos h.well
  have hn:j≠0:=by intro e;norm_num [e] at hj
  constructor
  · change Affine.determinant (Affine.jac (j • F v) (a v))<0
    rw [Affine.determinant_jac,smul_det,hj,one_mul]
    exact hx.neg
  simpa [Strand.mat,Wire.chart,Affine.jac,F,Bautin.model] using mul_ne_zero hn hy.ne'
theorem Deck.terminal (hj:j^2=1):Tendsto (ride c j) atBot (𝓝 (a v)):=by
  have hd: (-j)^2=1:=by rwa [neg_sq]
  have hk:((decode v).xNull ((decode v).A+c.h),(decode v).A+c.h)=a v:=by
    rw [h.high];exact (h.solve.self_of_nhds.form h.well).symm
  unfold ride
  simpa only [comp_def,neg_mul_neg,hk] using (c.stop (-j) hd).comp tendsto_neg_atBot_atTop
theorem Deck.way (hj:j^2=1):Nonempty (Way a c j):=by
  have hu:Strand.ToSaddle (Wire.chart a j) v (ride c j):=by
    have ha:=model_analytic (v:=v) h.well.mode.2.2.1
    have h₀: AnalyticAt ℝ (fun _ : Site=>j) v:=analyticAt_const
    refine ⟨(h₀.smul ha).prod h.smooth,?_,h.good hj,?_,h.terminal hj⟩
    · filter_upwards [h.solve] with w hw
      change vel (j • F w) (a w)=0
      rw [scaled,show (decode w).field.eval (a w)=0 from (Ascend.evalu ..).trans hw.eval,smul_zero]
    intro t
    have hd:HasDerivAt (fun t:ℝ=>j*t) j t:=by simpa using (hasDerivAt_id' t).const_mul j
    change HasDerivAt _ (vel (j • F v) (c.z (j*t))) t
    rw [scaled]
    exact (c.ode (j*t)).scomp t hd
  apply hu.slice
  have hn:j≠0:=by intro e;norm_num [e] at hj
  have hz:0<(decode v).A-c.M:=sub_pos.mpr c.positive
  change (vel (j • F v) (c.z (j*0))).1≠0
  rw [mul_zero,scaled,c.turn,Params.field_nullcline _ hz.ne']
  exact mul_ne_zero hn (ChamberLoopGeometry.bottom c).ne'

end Chambers.Sct.Jump.Shoal
