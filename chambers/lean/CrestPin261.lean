import CrestRoof261
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Crest
open FourCycles (Params)
open FourCycles.Confinement (slope slope_deriv c₁ c₂ det_eq)
open Ascend.Basin (Area Patch code form)
variable {p:Params} {y u:ℝ}

variable {v:Patch} {s:Plane}
theorem branch {b : Plane} (hq : 0<1+2*v.1.1) (hy : 0<b.2)
    (hs : (form v).field.eval b=0) (hd : (form v).field.det b ≠ 0) :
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
    exact right_ne_zero_of_mul hd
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


open Ascend.Basin.Vale (Pin)
def Tip (p:Params) (s:Plane):Prop:=p.A<s.2 ∧ p.field.eval s=0 ∧ p.field.det s<0
theorem tip (h:Area p) (hc:0<p.C):∃s,Tip p s:=by
  obtain ⟨u,hu,hr,hs⟩:=roof h hc
  have he:=h.pos.trans hu
  refine ⟨(p.xNull u,u),hu,?_,?_⟩
  · rw [p.field_nullcline he.ne',hr];rfl
  rw [det_eq p he.ne']
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos he) hs
theorem Tip.pin (h:Tip p s) (hp:Area p):∃a, Pin p s a:=by
  obtain ⟨a,hg,hc,he,ht⟩:=branch (v:=code p) hp.bank (hp.pos.trans h.1) h.2.1 h.2.2.ne
  exact ⟨a,hg,hc,he,ht⟩
end Chambers.Crest