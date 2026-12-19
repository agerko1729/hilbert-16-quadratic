import AscendValePace261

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

open scoped ContDiff
open FourCycles Confinement
variable {v : Patch}

theorem model_reg (h : Index (form v)) : AnalyticAt ℝ (fun z => model (form z)) v := by
  have hv : 1+2*v.1.1≠0 := h.bank.ne'
  apply ContDiffAt.analyticAt
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;> simp [model,form] <;> fun_prop

theorem vertex_good (hq : 0<1+2*v.1.1) : AnalyticAt ℝ (fun w => vertex (form w)) v := by
  apply ContDiffAt.analyticAt
  unfold vertex form Params.t;fun_prop (disch:=positivity)

theorem branch {b : Plane} (hq : 0<1+2*v.1.1) (hy : 0<b.2)
    (hs : (form v).field.eval b=0) (hd : 0 < (form v).field.det b) :
    ∃ a : Patch → Plane, a v=b ∧ AnalyticAt ℝ a v ∧
      (∀ᶠ u in 𝓝 v, (form u).field.eval (a u)=0) ∧
      (∀ᶠ w in 𝓝 (v,b), (form w.1).field.eval w.2=0 → a w.1=w.2) := by
  have he := Params.nullcline_of_mark hy hs
  rw [he,Params.field_nullcline _ hy.ne'] at hs
  have hR : (form v).R b.2 = 0 := congrArg Prod.fst hs
  let f (w : Patch × ℝ) := (form w.1).R w.2
  have hx : ContDiffAt ℝ ω (fun w : Patch × ℝ => (form w.1).xNull w.2) (v,b.2) := by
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
  have hi : (fderiv ℝ f (v,b.2) ∘L .inr ℝ Patch ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hz),?_⟩
    ext
    simp
  let Y := hc.implicitFunction hn hi
  have h₀ : Y v = b.2 := hc.implicitFunction_apply_self hn hi
  have haY : AnalyticAt ℝ Y v := (hc.contDiffAt_implicitFunction hn hi).analyticAt
  let a (u : Patch) := ((form u).xNull (Y u),Y u)
  have ha₀ : a v = b := by simp only [a,h₀]; exact he.symm
  have ha : AnalyticAt ℝ a v := by
    rw [← h₀] at hx
    exact (hx.analyticAt.comp (f := fun u => (u,Y u)) (x := v)
      (analyticAt_id.prod haY)).prod haY
  refine ⟨a,ha₀,ha,?_,?_⟩
  swap
  · have hc' : ContinuousAt (fun w : Patch × Plane => (w.1,w.2.2)) (v,b) :=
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

structure Pin (p : Params) (m : Plane) (a : Patch → Plane) : Prop where
  point : a (code p)=m
  smooth : AnalyticAt ℝ a (code p)
  trueAt : ∀ᶠ u in 𝓝 (code p), (form u).field.eval (a u)=0
  only : ∀ᶠ w in 𝓝 (code p,m), (form w.1).field.eval w.2=0 → a w.1=w.2

theorem pin (h : Mark p) : ∃ a,Pin p (vertex p) a := by
  obtain ⟨a,ha,hs,he,hh⟩ := branch (v:=code p) h.bank h.toArea.pos h.zero h.positive
  exact ⟨a,ha,hs,he,hh⟩

variable {a : Patch → Plane}
theorem Pin.match {f : Coeff} {b : Bool} (h : Pin p (vertex p) a) (u : Fleet f b p) :
    ∀ᶠ n in Peak.tail, a (code (u.v n))=u.a n := by
  have ht := u.fields.prodMk_nhds u.marks
  rw [u.here,u.atV] at ht
  filter_upwards [(ht.mono_left Peak.tail_le).eventually h.only] with n hn
  exact hn (u.nests n).low.zero

theorem Pin.vertex (h : Pin p (Ascend.vertex p) a) (hi : Mark p) :
    ∀ᶠ z in 𝓝 (code p),Mark (form z) → a z=Ascend.vertex (form z) := by
  have ht := (continuousAt_id.prodMk (vertex_good (v:=code p) hi.bank).continuousAt).eventually h.only
  filter_upwards [ht] with z hz he
  exact hz he.zero

end Chambers.Ascend.Basin.Vale
