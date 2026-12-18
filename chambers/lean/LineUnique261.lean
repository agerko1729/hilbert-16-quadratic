/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import LineDuration261
import FourCycles.DoubleWidth
import FourCycles.Disk
import FourCycles.Counting

/-! The annulus argument follows the construction in
FourCycles/DoubleWidth.lean. Every matched primitive orbit
yields a graph in the invariant-line chart. -/
open Set Function
noncomputable section
namespace Chambers.Line
open FourCycles
open FourCycles.Perko.Chart
variable {p : DoubleParams} {m : Plane}

theorem Shape.upper (h : Shape p) (L : Loop p.chart.field) : ∀ t, 0 < (L.z t).2 := by
  rcases half_plane L with hy|hy
  · exact hy
  obtain ⟨s,hs⟩ := damping_zero L
  simp [damping,DoubleParams.chart,h.zero] at hs
  have hv := hy s
  linarith

theorem Shape.marks (h : Shape p) (hm : m ∈ p.field.marks) :
    0 < m.2 ∧ m.1 = 0 ∧ p.R m.2 = 0 ∧ p.field.trace m = 1-m.2 := by
  obtain ⟨X,⟨⟨z,hz,hz',⟨T,hT,ht⟩,he⟩,_⟩,hh,hX⟩ := hm
  let L : Loop p.chart.field := ⟨z,hz,hz',T,hT,ht⟩
  obtain ⟨s,hs⟩ := (frame.surrounds_level (show Surrounds (range L.z) m from he.symm ▸ hX)).1
  simp only [height] at hs
  have hp := (h.upper L s).trans hs
  have ha := congrArg Prod.snd hh
  have hb := congrArg Prod.fst hh
  have hm : m.1 = 0 := by
    simpa [Field.eval,DoubleParams.field,DoubleParams.chart,Perko.Chart.field,Poly.eval,h.zero,hp.ne'] using ha
  refine ⟨hp,hm,?_,?_⟩
  · rw [h.R]
    simp [Field.eval,DoubleParams.field,DoubleParams.chart,Perko.Chart.field,Poly.eval,hm] at hb
    linarith
  simp [Field.trace,DoubleParams.field,DoubleParams.chart,Perko.Chart.field,Poly.dx,Poly.dy,h.zero,hm]
  ring

theorem Shape.exponent (h : Shape p) (he : m ∈ p.field.marks) (hh : p.field.trace m ≠ 0)
    (g : p.Graph m.2) : 0 < (m.2-1)*g.exponent := by
  obtain ⟨_,_,hr,ht⟩ := h.marks he
  rw [ht] at hh
  rcases lt_or_gt_of_ne (sub_ne_zero.mp hh) with h'|h'
  · exact mul_pos (sub_pos.mpr h') (h.repels _ hr h')
  exact mul_pos_of_neg_of_neg (sub_neg.mpr h') (h.attracts _ hr h')

theorem Shape.match_exp (h : Shape p) (he : p.field.eval m = 0) (A : Annulus p.field m) {x : ℝ}
    (hx : x ∈ Icc A.a A.b) (hf : rayReturn p.field m x = x) :
    ∃ g : p.Graph m.2, deriv (rayReturn p.field m) x = Real.exp g.exponent := by
  obtain ⟨L,⟨t,ht⟩,hno,hd⟩ := A.fixed_loop he hx hf
  have hm : Surrounds (range L.z) m := by
    apply frame.projected_enclosed p.chart.hor_T L he
    exact ⟨t,by simp [ht,launch]⟩
  obtain ⟨s⟩ := frame.nonempty_span L p.chart.hor_T
  obtain ⟨g,_,_,hg⟩ := p.graph_of_line h.zero L s (h.upper L) hm he
  refine ⟨g,?_⟩
  have hh := DoubleParams.span_integral_eq s hno
  exact hd.trans (congrArg Real.exp (hg.trans hh).symm)

theorem Shape.nest (hshape : Shape p) (hm : m ∈ p.field.marks) (ht : p.field.trace m ≠ 0) :
    (p.field.nest m).Subsingleton := by
  let ε := m.2-1
  have hε : ε ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp ((hshape.marks hm).2.2.2 ▸ ht)).symm
  intro Γ hΓ Λ hΛ
  by_contra! hne
  obtain ⟨A⟩ := nest_annulus (F := p.field) p.chart.hor_T hΓ hΛ hne
  have he := hΓ.2.1
  let P := rayReturn p.field m
  let d := fun x : ℝ => ε * (P x - x)
  have ha : P A.a = A.a := A.endpoint ⟨le_rfl,A.ab.le⟩ A.left
  have hb : P A.b = A.b := A.endpoint ⟨A.ab.le,le_rfl⟩ A.right
  have hd (x : ℝ) (hx : x ∈ Icc A.a A.b) : HasDerivAt d (ε * (deriv P x - 1)) x :=
    (((A.regular he hx).1.differentiableAt.hasDerivAt).sub (hasDerivAt_id' x)).const_mul ε
  have hcross (x : ℝ) (hx : x ∈ Icc A.a A.b) (h : d x = 0) : 0 < deriv d x := by
    have hf : P x = x := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hε)
    obtain ⟨g,hmul⟩ := hshape.match_exp he A hx hf
    rw [(hd x hx).deriv, show deriv P x = _ from hmul]
    rcases mul_pos_iff.mp (hshape.exponent hm ht g) with h | h
    · exact mul_pos h.1 (sub_pos.mpr (Real.one_lt_exp_iff.mpr h.2))
    · exact mul_pos_of_neg_of_neg h.1 (sub_neg.mpr (Real.exp_lt_one_iff.mpr h.2))
  have H := Excursion.upcross (f := d) A.ab (fun x hx => (hd x hx).differentiableAt)
    hcross (by simp [d,ha])
  simp [d,hb] at H

theorem Shape.only (h : Shape p) : p.field.marks.Subsingleton := by
  intro x hx y hy
  by_contra hn
  have ht := good_opposite ((disk_marks _).subset_good hx) ((disk_marks _).subset_good hy) hn
  have ha := (h.marks hx).1
  have hb := (h.marks hy).1
  simp [DoubleParams.field,DoubleParams.chart,Perko.Chart.field,Poly.dx] at ht
  exact ht.not_gt (mul_pos ha hb)

theorem Shape.unique (h : Shape p) (ht : ∀ m ∈ p.field.marks, p.field.trace m ≠ 0) :
    p.field.cycles.encard ≤ 1 := by
  apply Set.encard_le_one_iff_subsingleton.mpr
  intro x hx y hy
  obtain ⟨m,_,hm⟩ := (disk_marks _).cover hx
  obtain ⟨n,_,hn⟩ := (disk_marks _).cover hy
  have he : m∈p.field.marks := ⟨x,hm⟩
  have hmn := h.only he (show n∈p.field.marks from ⟨y,hn⟩)
  subst n
  exact h.nest he (ht m he) hm hn

end Chambers.Line
