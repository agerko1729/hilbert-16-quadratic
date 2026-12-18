/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import AscendClockRoot261

/-! The full coefficient tube restricts to the regular
two-column return family of SectionTransfer. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Joint
open FourCycles
open FourCycles.Variation (Input Germ point)
open FourCycles.Confinement
variable {p : Params} {a : Base → Plane} {x : ℝ} (v : Raw p a x)

theorem chart_D (p : Params) (x : ℝ) :
    HasDerivAt (fun t => chart p (point t 0)) rad x := by
  simp_rw [chart_point]
  exact (hasDerivAt_id x).prodMk (hasDerivAt_const x (base p))

@[simp] theorem chart_zero (p : Params) (x : ℝ) : chart p (x,0)=loc p x := chart_point _ _

include v in
theorem Raw.section_smooth : ContDiffAt ℝ 2 (sect a) (loc p x) :=
  (v.center.contDiffAt.comp (loc p x) contDiffAt_snd).add (contDiffAt_fst.prodMk contDiffAt_const)

def Raw.germ (hoff : (a (base p)).2≠p.A) : Germ p (gapD p a ∘ chart p) x where
  sec := sect a ∘ chart p
  time := v.time ∘ chart p
  pos := by simpa using v.pos
  root := by simpa using v.root
  disp := (by simpa using v.disp.contDiffAt : ContDiffAt ℝ 2 (gapD p a) (chart p (point x 0))) |>.comp _
    (chart_reg p).contDiffAt
  section_smooth := (by simpa using v.section_smooth : ContDiffAt ℝ 2 (sect a) (chart p (point x 0))) |>.comp _
    (chart_reg p).contDiffAt
  time_smooth := (by simpa using v.dtime : ContDiffAt ℝ 1 v.time (chart p (point x 0))) |>.comp _
    ((chart_reg p).of_le (by norm_num)).contDiffAt
  orientation := by
    have hd : HasDerivAt (fun t => point t 0) Variation.radial x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x (0:Plane))
    have hu : DifferentiableAt ℝ (sect a ∘ chart p) (point x 0) := by
      apply DifferentiableAt.comp
      · rw [chart_point];exact v.section_smooth.differentiableAt (by norm_num)
      exact (chart_reg p).contDiffAt.differentiableAt (by norm_num)
    have he := hu.hasFDerivAt.comp_hasDerivAt x hd
    have hh : HasDerivAt ((sect a ∘ chart p) ∘ fun t => point t 0) (1,0) x := by
      simpa only [Function.comp_def,chart_point,sect,loc] using launch_deriv (a (base p)) x
    rw [he.unique hh,Function.comp_apply,chart_point]
    simpa [FourCycles.wedge,sect,loc] using Variation.launch_positive v.zero v.upper v.positive
  returns := by
    have ht : Tendsto (chart p) (𝓝 (point x 0)) (𝓝 (loc p x)) := by
      simpa using (chart_reg p).continuous.tendsto (point x 0)
    filter_upwards [ht.eventually v.returns] with y hv
    simpa only [Function.comp_apply,chart_next,chart_fit] using hv
  upper := by simpa [sect,loc,launch] using v.upper
  off := fun _ => by simpa [sect,loc,launch] using hoff
  first := by simpa only [Function.comp_apply,chart_point] using v.first

def Raw.T := v.time (loc p x)
def Raw.start (_v : Raw p a x) := sect a (loc p x)

variable {L : Loop p.field}

structure Window (v : Raw p a x) (L : Loop p.field) where
  flow : ℝ × Point → Plane
  period : L.T = v.T
  begins : L.z 0 = v.start
  δ : ℝ
  pos : 0 < δ
  agrees : ∀ t ∈ Icc 0 (3*v.T), flow (t,loc p x) = L.z t
  smooth : ∀ t ∈ Icc 0 (3*v.T), ContDiffAt ℝ 2 flow (t,loc p x)
  ode : ∀ᶠ u in 𝓝 (loc p x), flow (0,u) = sect a u ∧ ∀ t ∈ Ioo (-δ) (3*v.T+δ),
    HasDerivAt (fun s => flow (s,u)) ((fit p u.2).field.eval (flow (t,u))) t

theorem window (hT : L.T = v.T) (he : L.z 0 = v.start) : Nonempty (Window v L) := by
  have ht : 0 ≤ 3*v.T := mul_nonneg (by norm_num) v.pos.le
  obtain ⟨f,U,hU,δ,hδ,hh,hf⟩ := Flow.analytic_along (Flow.coefficients p.field) ht (fun t _ => L.ode t)
  let w := fun u : Point => (Flow.coefficients (fit p u.2).field,sect a u)
  have hw : ContDiffAt ℝ 2 w (loc p x) := (((fit_reg p).of_le (by simp)).contDiffAt.comp _ contDiffAt_snd).prodMk v.section_smooth
  have h₀ : w (loc p x) = (Flow.coefficients p.field,L.z 0) := by simp [w,he,Raw.start,loc]
  have hz := hw.continuousAt.eventually (h₀.symm ▸ hU)
  let g := fun z : ℝ × Point => (w z.2,z.1)
  refine ⟨⟨f ∘ g,hT,he,δ,hδ,?_,?_,?_⟩⟩
  · intro t ht
    simpa only [Function.comp_apply,g,h₀] using hh _ ht
  · intro t ht
    have hd := ((hf _ hz.self_of_nhds).2 t ⟨by linarith [ht.1],by linarith [ht.2]⟩).1
    have hg : ContDiffAt ℝ 2 g (t,loc p x) :=
      (hw.comp (t,loc p x) contDiffAt_snd).prodMk contDiffAt_fst
    exact hd.contDiffAt.comp (t,loc p x) hg
  · filter_upwards [hz] with u hu
    exact ⟨(hf _ hu).1,fun t ht => ((hf _ hu).2 t ht).2⟩

namespace Window

variable {v} (w : Window v L)

theorem time_near : ∀ᶠ u in 𝓝 (loc p x), v.time u ∈ Ioo 0 (2*v.T) := by
  have he : v.time (loc p x) < 2*v.T := by unfold Raw.T; linarith [v.pos]
  exact v.dtime.continuousAt.eventually (Ioo_mem_nhds v.pos he)

theorem in_range {s : ℝ} (hs : s ∈ Icc 0 (3*v.T)) : s ∈ Ioo (-w.δ) (3*v.T+w.δ) :=
  ⟨by linarith [hs.1,w.pos],by linarith [hs.2,w.pos]⟩

theorem returns : ∀ᶠ u in 𝓝 (loc p x), w.flow (v.time u,u) = sect a (next (gapD p a) u) := by
  filter_upwards [w.ode,v.returns,time_near (v := v)] with u hu hh ht
  obtain ⟨z,h₀,hT,hz⟩ := hh
  have h₁ : Icc 0 (v.time u) ⊆ Icc 0 (3*v.T) := Icc_subset_Icc_right (by linarith [ht.2,ht.1])
  have hi := Field.segment_unique (f := fun t => w.flow (t,u))
    (fun t h => hu.2 _ (w.in_range (h₁ h))) hz (hu.1.trans h₀.symm) ⟨ht.1.le,le_rfl⟩
  exact hi.trans hT

def restrict (hoff : (a (base p)).2≠p.A) : Germ.Window (v.germ hoff) L where
  flow := fun z => w.flow (z.1,chart p z.2)
  period := by simpa [Germ.T,Raw.germ,Raw.T] using w.period
  begins := by simpa [Germ.start,Raw.germ,Raw.start] using w.begins
  δ := w.δ
  pos := w.pos
  agrees := by
    intro t ht
    simpa using w.agrees t (by simpa [Raw.germ,Germ.T,Raw.T] using ht)
  smooth := by
    intro t ht
    have hh := w.smooth t (by simpa [Raw.germ,Germ.T,Raw.T] using ht)
    have he : ContDiff ℝ 2 (fun z : ℝ × Input => (z.1,chart p z.2)) :=
      contDiff_fst.prodMk ((chart_reg p).comp contDiff_snd)
    rw [←chart_point] at hh
    exact hh.comp (t,point x 0) he.contDiffAt
  ode := by
    have ht := (chart_reg p).continuous.tendsto (point x 0)
    rw [chart_point] at ht
    filter_upwards [ht.eventually w.ode] with u hu
    simpa only [Raw.germ,Germ.T,Function.comp_apply,chart_fit,chart_point,Raw.T] using hu

end Window
end Chambers.Ascend.Joint