import AscendTerraceDock261

/-! Coordinates through the trace sheet including
both variable homogeneous coefficients. -/
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Ascend.Shelf
open FourCycles One.Stable Confinement
open Bautin (model)

abbrev Site := Plane × Base
def code (p : Params) : Site := ((p.q,p.C),p.A,p.e,height p (base p))
def form (z : Site) : Params :=
  ⟨z.1.1,z.1.2,z.2.1,z.2.2.1,(1+z.1.1)*(1+2*z.1.1)⁻¹^2-z.2.1*(z.1.2*z.2.1+z.2.2.1)+z.2.2.2⟩

@[simp] theorem recover (p : Params) : form (code p)=p := by
  unfold form code height base ceiling Params.t
  dsimp;congr 1;ring

@[simp] theorem height_form (v : Site) : height (form v) (base (form v))=v.2.2.2 := by
  unfold height base form ceiling Params.t;ring

@[simp] theorem record (z : Site) : code (form z)=z := by rw [code,height_form];rfl

variable {p : Params} {v : Site}

theorem valid (h : LargerSide (form v)) (hb : 0<(form v).β) :
    ∀ᶠ w in 𝓝 v, LargerSide (form w) ∧ 0<(form w).β := by
  have hq : 0<v.1.1 := h.left
  have hk : 0<1-v.1.1 := sub_pos.mpr h.right
  have hA : 0<v.2.1 := h.pos
  have hv : ContinuousAt (fun w => (form w).θ) v := by
    simp only [form,Params.θ,Params.k];fun_prop (disch:=positivity)
  have ht : ContinuousAt (fun w => 1+4*(form w).k*(form w).C) v := by
    simp only [form,Params.k];fun_prop
  have hl : ContinuousAt (fun w => (form w).β) v := by
    simp only [form,Params.β,Params.R,Params.xNull];fun_prop (disch:=positivity)
  filter_upwards [continuousAt_fst.fst.eventually_mem (Ioo_mem_nhds hq h.right),
    continuousAt_snd.fst.eventually_mem (Ioi_mem_nhds hA),
    hv.eventually_mem (Iio_mem_nhds h.theta),ht.eventually_mem (Ioi_mem_nhds h.contrast),
    hl.eventually_mem (Ioi_mem_nhds hb)] with w hq ha hv ht hl
  exact ⟨⟨ha,hq.1,hq.2,ht,hv⟩,hl⟩

theorem smooth (hq : 0<v.1.1) : AnalyticAt ℝ (fun w => Flow.coefficients (form w).field) v := by
  apply ContDiffAt.analyticAt
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;> simp [Flow.coefficients,form,Params.field] <;> fun_prop (disch:=positivity)

theorem works (hq : 0<v.1.1) : ContinuousAt (fun w => model (form w)) v := by
  apply continuousAt_pi.mpr
  intro i
  fin_cases i <;> simp [model,form] <;> fun_prop (disch:=positivity)

theorem vertex_good (hq : 0<v.1.1) : AnalyticAt ℝ (fun w => vertex (form w)) v := by
  apply ContDiffAt.analyticAt
  unfold vertex form Params.t;fun_prop (disch:=positivity)

theorem branch {b : Plane} (hq : 0<v.1.1) (hy : 0<b.2)
    (hs : (form v).field.eval b=0) (hd : 0 < (form v).field.det b) :
    ∃ a : Site → Plane, a v=b ∧ AnalyticAt ℝ a v ∧
      (∀ᶠ u in 𝓝 v, (form u).field.eval (a u)=0) ∧
      (∀ᶠ w in 𝓝 (v,b), (form w.1).field.eval w.2=0 → a w.1=w.2) := by
  have he := Params.nullcline_of_mark hy hs
  rw [he,Params.field_nullcline _ hy.ne'] at hs
  have hR : (form v).R b.2 = 0 := congrArg Prod.fst hs
  let f (w : Site × ℝ) := (form w.1).R w.2
  have hx : ContDiffAt ℝ ω (fun w : Site × ℝ => (form w.1).xNull w.2) (v,b.2) := by
    unfold Params.xNull form
    fun_prop (disch:=positivity)
  have hc : ContDiffAt ℝ ω f (v,b.2) := by
    unfold f Params.R
    simp only [form] at hx ⊢
    fun_prop (disch:=positivity)
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hz : fderiv ℝ f (v,b.2) (0,1) ≠ 0 := by
    have hh := (hc.differentiableAt hn).hasFDerivAt.comp_hasDerivAt b.2
      ((hasDerivAt_const b.2 v).prodMk (hasDerivAt_id b.2))
    have heq : fderiv ℝ f (v,b.2) (0,1) = slope (form v) b.2 := by
      have ht : HasDerivAt (form v).R (fderiv ℝ f (v,b.2) (0,1)) b.2 := by
        simpa only [Function.comp_def,id_eq,f] using hh
      exact ht.unique (slope_deriv (form v) hy.ne')
    rw [heq]
    rw [he,det_eq (form v) hy.ne'] at hd
    exact right_ne_zero_of_mul hd.ne'
  have hi : (fderiv ℝ f (v,b.2) ∘L .inr ℝ Site ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hz),?_⟩
    ext
    simp
  let Y := hc.implicitFunction hn hi
  have h₀ : Y v = b.2 := hc.implicitFunction_apply_self hn hi
  have haY : AnalyticAt ℝ Y v := (hc.contDiffAt_implicitFunction hn hi).analyticAt
  let a (u : Site) := ((form u).xNull (Y u),Y u)
  have ha₀ : a v = b := by simp only [a,h₀]; exact he.symm
  have ha : AnalyticAt ℝ a v := by
    rw [← h₀] at hx
    exact (hx.analyticAt.comp (f := fun u => (u,Y u)) (x := v)
      (analyticAt_id.prod haY)).prod haY
  refine ⟨a,ha₀,ha,?_,?_⟩
  swap
  · have hc' : ContinuousAt (fun w : Site × Plane => (w.1,w.2.2)) (v,b) :=
      continuousAt_fst.prodMk continuousAt_snd.snd
    filter_upwards [hc'.eventually (hc.eventually_apply_eq_iff_implicitFunction hn hi),
      continuousAt_snd.snd.eventually_mem (Ioi_mem_nhds hy)] with w hw hy' he'
    have he'₀ := Params.nullcline_of_mark hy' he'
    rw [he'₀,Params.field_nullcline _ hy'.ne'] at he'
    have hr : f (w.1,w.2.2)=f (v,b.2) := (congrArg Prod.fst he').trans hR.symm
    have hh : Y w.1=w.2.2 := hw.mp hr
    simp only [a,hh]
    exact he'₀.symm
  filter_upwards [hc.eventually_apply_implicitFunction hn hi,
    haY.continuousAt.eventually_ne (h₀.trans_ne hy.ne')] with u hh hy'
  have heq : (form u).R (Y u) = 0 := by
    change (form u).R (Y u) = (form v).R b.2 at hh
    simpa only [hR] using hh
  change (form u).field.eval ((form u).xNull (Y u),Y u) = 0
  rw [Params.field_nullcline _ hy',heq]
  rfl

end Chambers.Ascend.Shelf