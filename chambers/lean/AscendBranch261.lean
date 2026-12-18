/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import AscendSourceVariation261
import FourCycles.StableVariation

/-! Continuation in the three affine coefficients, adapting the scalar
implicit function proof from FourCycles.StableVariation. -/
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Ascend
open FourCycles One.Stable Confinement

abbrev Base := ℝ × Plane
def base (p : Params) : Base := (p.A,p.e,p.j)
def fit (p : Params) (v : Base) : Params := ⟨p.q,p.C,v.1,v.2.1,v.2.2⟩
@[simp] theorem original (p : Params) : fit p (base p)=p := rfl
@[simp] theorem base_fit (p : Params) (v : Base) : base (fit p v)=v := rfl

variable {p : Params} {v : Base}
theorem branch {b : Plane} (hq : 1+2*p.q≠0) (hy : 0<b.2)
    (hs : (fit p v).field.eval b=0) (hd : 0 < (fit p v).field.det b) :
    ∃ a : Base → Plane, a v=b ∧ AnalyticAt ℝ a v ∧
      (∀ᶠ u in 𝓝 v, (fit p u).field.eval (a u)=0) ∧
      (∀ᶠ w in 𝓝 (v,b), (fit p w.1).field.eval w.2=0 → a w.1=w.2) := by
  have he := Params.nullcline_of_mark hy hs
  rw [he,Params.field_nullcline _ hy.ne'] at hs
  have hR : (fit p v).R b.2 = 0 := congrArg Prod.fst hs
  let f (w : Base × ℝ) := (fit p w.1).R w.2
  have hx : ContDiffAt ℝ ω (fun w : Base × ℝ => (fit p w.1).xNull w.2) (v,b.2) := by
    unfold Params.xNull fit
    fun_prop (disch := exact mul_ne_zero hq hy.ne')
  have hc : ContDiffAt ℝ ω f (v,b.2) := by
    unfold f Params.R
    simp only [fit] at hx ⊢
    fun_prop
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hz : fderiv ℝ f (v,b.2) (0,1) ≠ 0 := by
    have hh := (hc.differentiableAt hn).hasFDerivAt.comp_hasDerivAt b.2
      ((hasDerivAt_const b.2 v).prodMk (hasDerivAt_id b.2))
    have heq : fderiv ℝ f (v,b.2) (0,1) = slope (fit p v) b.2 := by
      have ht : HasDerivAt (fit p v).R (fderiv ℝ f (v,b.2) (0,1)) b.2 := by
        simpa only [Function.comp_def,id_eq,f] using hh
      exact ht.unique (slope_deriv (fit p v) hy.ne')
    rw [heq]
    rw [he,det_eq (fit p v) hy.ne'] at hd
    exact right_ne_zero_of_mul hd.ne'
  have hi : (fderiv ℝ f (v,b.2) ∘L .inr ℝ Base ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hz),?_⟩
    ext
    simp
  let Y := hc.implicitFunction hn hi
  have h₀ : Y v = b.2 := hc.implicitFunction_apply_self hn hi
  have haY : AnalyticAt ℝ Y v := (hc.contDiffAt_implicitFunction hn hi).analyticAt
  let a (u : Base) := ((fit p u).xNull (Y u),Y u)
  have ha₀ : a v = b := by simp only [a,h₀]; exact he.symm
  have ha : AnalyticAt ℝ a v := by
    rw [← h₀] at hx
    exact (hx.analyticAt.comp (f := fun u => (u,Y u)) (x := v)
      (analyticAt_id.prod haY)).prod haY
  refine ⟨a,ha₀,ha,?_,?_⟩
  swap
  · have hc' : ContinuousAt (fun w : Base × Plane => (w.1,w.2.2)) (v,b) :=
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
  have heq : (fit p u).R (Y u) = 0 := by
    change (fit p u).R (Y u) = (fit p v).R b.2 at hh
    simpa only [hR] using hh
  change (fit p u).field.eval ((fit p u).xNull (Y u),Y u) = 0
  rw [Params.field_nullcline _ hy',heq]
  rfl

open ChamberSourceVariation (affine ray)
def lane (p : Params) (s : Plane) : Base := base (affine p s)
@[simp] theorem lane_zero (p : Params) : lane p 0=base p := by simp [lane]
@[simp] theorem fit_lane (p : Params) (s : Plane) : fit p (lane p s)=affine p s := rfl
theorem lane_reg (p : Params) : ContDiff ℝ ω (lane p) := by
  unfold lane base affine
  fun_prop

theorem lane_branch {m : Plane} (hp : p.saddleRange) (hy : 0<m.2) (hm : m∈p.field.good) :
    ∃ a : Plane → Plane, a 0=m ∧ AnalyticAt ℝ a 0 ∧ ∀ᶠ u in 𝓝 0, (affine p u).field.eval (a u)=0 := by
  obtain ⟨a,h₀,ha,he,_⟩ := branch (v:=base p) hp.2.2.2 hy hm.1 (good_det hm)
  rw [←lane_zero p] at h₀ ha he
  refine ⟨a ∘ lane p,h₀,ha.comp (lane_reg p).contDiffAt.analyticAt,?_⟩
  simpa only [Function.comp_apply,fit_lane] using (lane_reg p).continuous.continuousAt.eventually he

theorem fit_reg (p : Params) : ContDiff ℝ ω (fun u : Base => Flow.coefficients (fit p u).field) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [Flow.coefficients,fit,Params.field] <;> fun_prop

theorem regular_ray {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → Params}
    {a : E → Plane} {x : ℝ} {v : E}
    (hg : AnalyticAt ℝ (fun u => Flow.coefficients (g u).field) v) (ha : AnalyticAt ℝ a v)
    (hr : HasRay (g v).field (a v) x) (hv : (g v).field.eval (a v)=0) :
    AnalyticAt ℝ (fun u : ℝ × E => delta (g u.2).field (a u.2) u.1) (x,v) ∧
      ∀ᶠ u in 𝓝 (x,v), HasRay (g u.2).field (a u.2) u.1 := by
  let b (u : ℝ × E) := ((Flow.coefficients (g u.2).field,a u.2),u.1)
  have hb : AnalyticAt ℝ b (x,v) :=
    ((hg.prod ha).comp (x:=(x,v)) analyticAt_snd).prod analyticAt_fst
  obtain ⟨h,h'⟩ := hr.family hv
  change AnalyticAt ℝ rayDisp (b (x,v)) at h
  change ∀ᶠ u in 𝓝 (b (x,v)), _ at h'
  constructor
  · simpa only [Function.comp_def,b,rayDisp,Flow.field_coefficients] using h.comp hb
  · simpa only [b,Flow.field_coefficients] using hb.continuousAt.eventually h'

theorem lane_smooth (p : Params) : ContDiff ℝ ω (fun u => Flow.coefficients (affine p u).field) := by
  simpa only [Function.comp_def,fit_lane] using (fit_reg p).comp (lane_reg p)

end Chambers.Ascend
