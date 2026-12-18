/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import AscendClockVariation261
import AscendFlatCubic261

/-! Adaptation of RayVariation in the pinned sources
to the full slice, retaining the time of return. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Joint
open FourCycles (Params Field)
open FourCycles
open FourCycles.Variation (Input Germ point)
open FourCycles.Confinement
variable {p : Params} {a : Base → Plane} {x : ℝ}

def sect (a : Base → Plane) (u : Point) := launch (a u.2) u.1
def data (p : Params) (a : Base → Plane) (u : Point) : FourCycles.Flow.Data × ℝ :=
  ((FourCycles.Flow.coefficients (fit p u.2).field,a u.2),u.1)
def next (D : Point → ℝ) (u : Point) : Point := u + D u • rad
theorem next_snd (D : Point → ℝ) (u : Point) : (next D u).2=u.2 := by simp [next,rad]
theorem sec_next (p : Params) (a : Base → Plane) (u : Point) :
    sect a (next (gapD p a) u) = a u.2+(rayReturn (fit p u.2).field (a u.2) u.1,0) := by
  simp [sect,launch,next,rad,gapD,FourCycles.Confinement.delta]

def chart (p : Params) (s : Input) : Point := (s.1,base (p.vary s.2))
def loc (p : Params) (x : ℝ) : Point := (x,base p)
@[simp] theorem chart_fit (p : Params) (s : Input) : fit p (chart p s).2=p.vary s.2 := rfl
@[simp] theorem chart_point (p : Params) (x : ℝ) : chart p (point x 0)=loc p x := by
  simp [chart,loc]
theorem chart_reg (p : Params) : ContDiff ℝ 2 (chart p) := by
  unfold chart base Params.vary;fun_prop
theorem chart_next (p : Params) (D : Point → ℝ) (s : Input) :
    chart p (FourCycles.Variation.next (D ∘ chart p) s)=next D (chart p s) := by
  simp [chart,next,FourCycles.Variation.next,FourCycles.Variation.radial,rad]

structure Raw (p : Params) (a : Base → Plane) (x : ℝ) where
  root : gapD p a (loc p x)=0
  disp : AnalyticAt ℝ (gapD p a) (loc p x)
  center : AnalyticAt ℝ a (base p)
  zero : p.field.eval (a (base p))=0
  upper : 0<(a (base p)).2
  positive : 0<x
  time : Point → ℝ
  pos : 0<time (loc p x)
  dtime : ContDiffAt ℝ 1 time (loc p x)
  returns : ∀ᶠ u in 𝓝 (loc p x), ∃ z : ℝ → Plane, z 0=sect a u ∧ z (time u)=sect a (next (gapD p a) u) ∧
    ∀ t∈Icc 0 (time u), HasDerivAt z ((fit p u.2).field.eval (z t)) t
  first : ∀ z : ℝ → Plane, z 0=sect a (loc p x) →
    (∀ t∈Icc 0 (time (loc p x)), HasDerivAt z (p.field.eval (z t)) t) →
      ∀ t∈Ioo 0 (time (loc p x)), z t≠z 0

theorem data_zero : data p a (loc p x)=((FourCycles.Flow.coefficients p.field,a (base p)),x) := by
  simp [data,loc]
theorem data_smooth (ha : AnalyticAt ℝ a (base p)) :
    ContDiffAt ℝ 2 (data p a) (loc p x) :=
  ((((fit_reg p).of_le (by simp)).contDiffAt.prodMk ha.contDiffAt).comp
    (loc p x) contDiffAt_snd).prodMk contDiffAt_fst

theorem raw (ha : AnalyticAt ℝ a (base p)) (hy : 0<(a (base p)).2)
    (he : p.field.eval (a (base p))=0) (h : HasRay p.field (a (base p)) x)
    (hz : gapD p a (loc p x)=0) : Nonempty (Raw p a x) := by
  obtain ⟨T,hT,f,H,h₀,_,hno,hf⟩ := h.chart he
  let u := loc p x
  let E := fun y => enter (data p a y)
  let time := H.time ∘ E
  let z := fun y t => a y.2 + H.flow (E y,t)
  have e₀ : E u = (Flow.coefficients (p.field.about (a (base p))),f 0) := by
    simp only [E,u,data_zero,enter,aboutCoeff,Flow.field_coefficients,h₀]
  have eT : time u = T := by simp only [time,Function.comp_apply,e₀,H.time_eq]
  have ed : ContDiffAt ℝ 2 (data p a) u := data_smooth ha
  have ec : ContDiffAt ℝ 2 E u := (enter_smooth.of_le (by simp)).contDiffAt.comp u ed
  have et : ContDiffAt ℝ 1 time u := by
    have hh := H.analytic_time
    rw [←e₀] at hh
    exact hh.contDiffAt.comp u (ec.of_le (by norm_num))
  have hdisp := (regular_ray (fit_reg p).contDiffAt.analyticAt ha (by simpa using h) (by simpa using he)).1
  have hh : ∀ᶠ y in 𝓝 u, z y 0 = sect a y ∧ z y (time y) = sect a (next (gapD p a) y) ∧
      ∀ t ∈ Icc 0 (time y), HasDerivAt (z y) ((fit p y.2).field.eval (z y t)) t := by
    have hg := H.regular
    rw [←e₀] at hg
    rw [←data_zero (p := p) (a := a) (x := x)] at hf
    have hup : time u < T+H.δ := by rw [eT]; linarith [H.pos]
    filter_upwards [ec.continuousAt.eventually hg,ed.continuousAt.eventually hf,
      et.continuousAt.eventually (gt_mem_nhds hup)] with y hg hf ht
    have ev (t : ℝ) (h : t ∈ Icc 0 (time y)) :
        HasDerivAt (fun s => H.flow (E y,s)) (((fit p y.2).field.about (a y.2)).eval (H.flow (E y,t))) t :=
      (hg.2 t ⟨by linarith [H.pos,h.1],h.2.trans_lt ht⟩).2
    refine ⟨?_,?_,Field.about_arc ev⟩
    · change a y.2 + H.flow (E y,0) = _
      rw [hg.1]
      rfl
    · rw [sec_next]
      exact congrArg (a y.2 + ·) hf.2
  have hfirst : ∀ g : ℝ → Plane, g 0 = sect a u →
      (∀ t ∈ Icc 0 (time u), HasDerivAt g (p.field.eval (g t)) t) →
      ∀ t ∈ Ioo 0 (time u), g t ≠ g 0 := by
    intro g hg hd t ht he
    have hr := hh.self_of_nhds
    rw [show fit p u.2 = p from original p] at hr
    have hu := Field.segment_unique hd hr.2.2 (hg.trans hr.1.symm) (Ioo_subset_Icc_self ht)
    have hi : t ∈ Ioo 0 T := by rwa [eT] at ht
    have hv : z u t = a (base p) + f t := by
      simp only [z,e₀,H.agrees t (Ioo_subset_Icc_self hi)]
      rfl
    have hf : f t = (x,0) := add_left_cancel (hv.symm.trans (hu.symm.trans (he.trans hg)))
    exact hno _ hi (hf.symm ▸ (show (x,(0:ℝ)) ∈ FourCycles.Rotation.ray from ⟨h.pos,rfl⟩))
  exact ⟨⟨hz,hdisp,ha,he,hy,h.pos,time,eT.symm ▸ hT,et,hh.mono (fun _ h => ⟨_,h⟩),hfirst⟩⟩

end Chambers.Ascend.Joint