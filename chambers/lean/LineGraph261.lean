/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import FourCycles.DoubleDuration
import FourCycles.CutRatio

/-! Adapted from FourCycles/DoubleGraph.lean in the pinned
development. Its graph is unchanged. The damping identity here
requires K=0 and there is no assumption that 1<K. -/
noncomputable section
open Set Filter
open scoped Topology
namespace FourCycles.DoubleParams
variable {p : DoubleParams}

theorem damping_line (p : DoubleParams) (hk : p.K=0) {y : ℝ} (hy : y ≠ 0) :
    p.chart.damping y = -p.A y/y := by
  simp [Perko.Chart.damping,chart,A,hk]
  field_simp
  ring

open Perko.Chart

private theorem line_exp_eq {y : ℝ} (hy : 0 < y) :
    Real.exp (-p.chart.q * Real.log y) = p.S y / y := by
  unfold S k
  rw [Real.rpow_def_of_pos hy,
    show Real.log y * (1 - p.q) = -p.chart.q * Real.log y + Real.log y by
      change _ = -p.q * _ + _
      ring, Real.exp_add, Real.exp_log hy, mul_div_cancel_right₀ _ hy.ne']

variable (L : Loop p.chart.field)

private theorem branch_of_line (hp : p.K=0) (hy : ∀ t, 0 < y L t)
    {a b l h : ℝ} (z : Pullback (y L) a b l h)
    (hn : ∀ t ∈ Ioo a b, scaled L t ≠ 0) (t₀ : ℝ) :
    ∃ d : Branch p l h, d.v = scaled L ∘ z.x ∧ d.τ = clock L t₀ ∘ z.x := by
  have hv : Continuous (scaled L) :=
    continuous_iff_continuousAt.mpr fun t => (scaled_velocity L t).continuousAt
  have hc : Continuous (clock L t₀) :=
    continuous_iff_continuousAt.mpr fun t => (clock_deriv L t₀ t).continuousAt
  have hd (r : ℝ) (hr : r ∈ Ioo l h) :
      HasDerivAt z.x (p.S r / (r ^ 2 * scaled L (z.x r))) r := by
    have he := z.right r (Ioo_subset_Icc_self hr)
    have hw := hn _ (z.interior hr)
    have hpr : 0 < r := he ▸ hy (z.x r)
    have hs := (p.S_pos hpr).ne'
    have hh := scaled_eq L (hy (z.x r))
    rw [he] at hh
    have hne : (p.chart.field.eval (L.z (z.x r))).2 ≠ 0 := by
      intro h
      rw [h, mul_zero] at hh
      exact hw hh
    refine (z.deriv hr (L.ode _).snd hne).congr_deriv ?_
    rw [hh]
    field_simp
  refine ⟨⟨_, _, hv.comp_continuousOn z.cont, hc.comp_continuousOn z.cont, ?_, ?_⟩, rfl, rfl⟩
  · intro r hr
    have he := z.right r (Ioo_subset_Icc_self hr)
    have hw := hn _ (z.interior hr)
    have hpr : 0 < r := he ▸ hy (z.x r)
    refine ((scaled_velocity L _).comp r (hd r hr)).congr_deriv ?_
    rw [u, he, line_exp_eq hpr, p.damping_line hp hpr.ne']
    unfold force Fd DoubleParams.R
    simp only [Function.comp_apply]
    field_simp
    ring
  · intro r hr
    have he := z.right r (Ioo_subset_Icc_self hr)
    have hw := hn _ (z.interior hr)
    have hpr : 0 < r := he ▸ hy (z.x r)
    refine ((clock_deriv L t₀ _).comp r (hd r hr)).congr_deriv ?_
    rw [he, p.damping_line hp hpr.ne']
    unfold Fd
    simp only [Function.comp_apply]
    field_simp

/-- A divergence traversal from the actual physical turns. -/
theorem graph_of_line (p : DoubleParams) (hp : p.K=0)
    (L : Loop p.chart.field) (s : frame.Span L) (hy : ∀ t, 0 < (L.z t).2) {m : Plane}
    (hm : Surrounds (range L.z) m) (he : p.chart.field.eval m = 0) :
    ∃ g : Graph p m.2, g.l = (L.z s.a).2 ∧ g.h = (L.z s.b).2 ∧
      g.exponent = ∫ t in s.a..s.c, p.chart.field.trace (L.z t) := by
  let l := y L s.a
  let h := y L s.b
  have hcl : y L s.c = l := congrArg Prod.snd s.closed
  have hmc : m.2 ∈ Ioo l h := by
    obtain ⟨⟨r, hr⟩, ⟨t, ht⟩⟩ := frame.surrounds_level hm
    simpa only [height] using! And.intro ((s.lo r).trans_lt hr) (ht.trans_le (s.hi t))
  obtain ⟨h₁,h₂⟩ := restoring_signs L hy s m hm he
  have ha : StrictMonoOn (y L) (Icc s.a s.b) := by simpa only [height] using s.mono
  have hb : StrictAntiOn (y L) (Icc s.b s.c) := by simpa only [height] using s.anti
  obtain ⟨i⟩ : Nonempty (Pullback (y L) s.a s.b l h) :=
    Pullback.of_mono s.ab.le L.continuous.snd.continuousOn ha rfl rfl
  obtain ⟨j⟩ : Nonempty (Pullback (y L) s.b s.c l h) :=
    Pullback.of_anti s.bc.le L.continuous.snd.continuousOn hb rfl hcl
  have hi₁ : i.x l = s.a := i.left _ ⟨le_rfl, s.ab.le⟩
  have hi₂ : i.x h = s.b := i.left _ ⟨s.ab.le, le_rfl⟩
  have hj₁ : j.x l = s.c :=
    (congrArg j.x hcl.symm).trans (j.left _ ⟨s.bc.le, le_rfl⟩)
  have hj₂ : j.x h = s.b := j.left _ ⟨le_rfl, s.bc.le⟩
  have hs (t : ℝ) : 0 < p.S (y L t) / (y L t) ^ 2 :=
    div_pos (p.S_pos (hy t)) (sq_pos_of_pos (hy t))
  have hpos (t : ℝ) (ht : t ∈ Ioo s.a s.b) : 0 < scaled L t := by
    rw [scaled_eq L (hy t), ← height (p.chart.field.eval _)]
    exact mul_pos (hs t) (s.up t ht)
  have hneg (t : ℝ) (ht : t ∈ Ioo s.b s.c) : scaled L t < 0 := by
    rw [scaled_eq L (hy t), ← height (p.chart.field.eval _)]
    exact mul_neg_of_pos_of_neg (hs t) (s.down t ht)
  have va : scaled L s.a = 0 := by
    rw [scaled_eq L (hy _), ← height (p.chart.field.eval _), s.bottom, mul_zero]
  have vb : scaled L s.b = 0 := by
    rw [scaled_eq L (hy _), ← height (p.chart.field.eval _), s.top, mul_zero]
  have vc : scaled L s.c = 0 := by simpa only [scaled, u, v, y, s.closed] using va
  obtain ⟨r, hr, hr'⟩ := branch_of_line L hp hy i (fun t ht => (hpos t ht).ne') s.a
  obtain ⟨d, hd, hd'⟩ := branch_of_line L hp hy j (fun t ht => (hneg t ht).ne) s.a
  let g : Graph p m.2 := ⟨l, h, hy s.a, hmc, h₁, h₂, r, d,
    fun t ht => by rw [hr]; exact hpos _ (i.interior ht),
    fun t ht => by rw [hd]; exact hneg _ (j.interior ht),
    by rw [hr, Function.comp_apply, hi₁, va], by rw [hd, Function.comp_apply, hj₁, vc],
    by rw [hr, Function.comp_apply, hi₂, vb], by rw [hd, Function.comp_apply, hj₂, vb]⟩
  refine ⟨g, rfl, rfl, ?_⟩
  change (r.τ h - d.τ h) - (r.τ l - d.τ l) = _
  simp only [hr', hd', Function.comp_apply, hi₁, hj₁, hi₂, hj₂, sub_self,
    clock, u, y, s.closed, intervalIntegral.integral_same]
  ring


end FourCycles.DoubleParams
