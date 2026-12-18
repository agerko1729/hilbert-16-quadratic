/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import OffsetTracks261
import LineUnique261
/-! A same-sign crossing criterion in the upper half-plane,
for either sign of the exponent. The annulus construction
is adapted from FourCycles/DoubleWidth. -/
open Set Function
noncomputable section
namespace Chambers.Offset
open FourCycles
open FourCycles.Perko.Chart
variable {p : DoubleParams} {m : Plane}

theorem above (L : Loop p.chart.field) (hm : Surrounds (range L.z) m) (hp : 0 < m.2) :
    ∀ t, 0 < (L.z t).2 := by
  rcases half_plane L with hy|hy
  · exact hy
  obtain ⟨s,hs⟩ := (frame.surrounds_level hm).2
  simp only [height] at hs
  exact ((hp.trans hs).not_gt (hy s)).elim

theorem Shape.trace_ne (h : Shape p) (he : p.field.eval m = 0) (ht : p.field.trace m ≠ 0) :
    m.2 ≠ 1 := by
  intro hn
  have hm := congrArg Prod.snd he
  simp [Field.eval,DoubleParams.field,DoubleParams.chart,Perko.Chart.field,Poly.eval,hn] at hm
  have hh := h.opp.2.2.2.2
  apply ht
  simp [Field.trace,DoubleParams.field,DoubleParams.chart,Perko.Chart.field,Poly.dx,Poly.dy,hn]
  field_simp at hm
  linarith

theorem Shape.match_exp (h : Shape p) (he : p.field.eval m = 0) (hp : 0 < m.2) (A : Annulus p.field m) {x : ℝ}
    (hx : x ∈ Icc A.a A.b) (hf : rayReturn p.field m x = x) :
    ∃ g : p.Graph m.2, deriv (rayReturn p.field m) x = Real.exp g.exponent := by
  obtain ⟨L,⟨t,ht⟩,hno,hd⟩ := A.fixed_loop he hx hf
  have hm : Surrounds (range L.z) m := by
    apply frame.projected_enclosed p.chart.hor_T L he
    exact ⟨t,by simp [ht,launch]⟩
  obtain ⟨s⟩ := frame.nonempty_span L p.chart.hor_T
  obtain ⟨g,_,_,hg⟩ := p.graph_of_offset h.opp L s (above L hm hp) hm he
  refine ⟨g,?_⟩
  have hh := DoubleParams.span_integral_eq s hno
  exact hd.trans (congrArg Real.exp (hg.trans hh).symm)

theorem Shape.nest (hshape : Shape p) (hp : 0 < m.2) {ε : ℝ}
    (hε : ε ≠ 0) (hexp : ∀ g : p.Graph m.2, 0 < ε*g.exponent) :
    (p.field.nest m).Subsingleton := by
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
    obtain ⟨g,hmul⟩ := hshape.match_exp he hp A hx hf
    rw [(hd x hx).deriv, show deriv P x = _ from hmul]
    rcases mul_pos_iff.mp (hexp g) with h | h
    · exact mul_pos h.1 (sub_pos.mpr (Real.one_lt_exp_iff.mpr h.2))
    · exact mul_pos_of_neg_of_neg h.1 (sub_neg.mpr (Real.exp_lt_one_iff.mpr h.2))
  have H := Excursion.upcross (f := d) A.ab (fun x hx => (hd x hx).differentiableAt)
    hcross (by simp [d,ha])
  simp [d,hb] at H

end Chambers.Offset
