/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import FourCycles.EqualMean
import FourCycles.RegularNests
import FourCycles.LowerRepels
import FourCycles.UpperNegative

/-!
Matched periods, neutral ray signs and residue restrictions in the
degree-zero case with one real direction. Adapted from the corresponding
duration and counting arguments of FourCycles.
-/

open Set FourCycles
noncomputable section
namespace ChamberInputs

open One in
/-- Includes the index -1. -/
theorem one_negative_duration {p : Params} (hp : p.oneDirection) (hq : p.q < 0)
    (s : Saddle.Flights p) : s.e.duration < s.i.duration := by
  rcases hp.2.2.1.lt_or_gt with hq' | hq'
  · rcases lt_or_ge p.q (-1) with h | h
    · exact low_duration hp h s
    have hc : c₁ p ≤ 0 := by
      apply mul_nonpos_of_nonpos_of_nonneg _ (sq_nonneg p.t)
      linarith only [h,mul_neg_of_neg_of_pos (show 1+2*p.q < 0 by linarith) hp.1]
    exact monotone_duration hp hq (fun _ hy => derivative_positive hp hq hc hy) s
  exact negative_duration hp hq' hq (sink_impossible hp hq' hq s) s

theorem one_opposite_unique {p : Params} (hp : p.oneDirection)
    {m : Plane} (hy : 0 < m.2) : (p.field.nest m).Subsingleton :=
  One.nest_oneDirection hp (Saddle.regular_nest (p.saddleRange_of_cases (.inr hp)) hy)

/-- Necessary mark and residue signs for two distinct isolated cycles.
In particular no generic exclusion of a vanishing upper residue is used. -/
theorem one_double_multiple {p : DoubleParams} (hp : p.regular)
    (hq : p.q < 0 ∨ 1 < p.q) (hl : p.L < -1/(4*(1+2*p.q)^2))
    {a : Plane} (hy : 0 < a.2) (htr : p.field.trace a ≠ 0)
    (h : ¬ (p.field.nest a).Subsingleton) :
    (p.field.nest a).encard ≤ 2 ∧
      ((p.q < 0 ∧ p.K < a.2 ∧ 0 < p.U ∧ p.V < 0) ∨
       (1 < p.q ∧ a.2 < 1 ∧ p.U < 0 ∧ 0 ≤ p.V)) := by
  have hex : (p.field.nest a).Nonempty := by
    by_contra hn
    exact h (fun x hx _ _ => (hn ⟨x,hx⟩).elim)
  obtain ⟨Γ,hΓ⟩ := hex
  obtain ⟨g,_⟩ := p.graph_of_nest hp hy hΓ
  have hL := p.L_neg hp hl
  rcases hq with hq | hq
  · have hm : p.K < a.2 := by
      by_contra! hb
      apply h
      apply p.unique_of_sign hp hy (-1)
      intro v hv
      rw [neg_one_mul,neg_pos]
      exact v.all_inside hv hp hq hl hb
    obtain ⟨_,hh⟩ := g.high_active hp.1 hm
    have hv := g.V_neg hp.1 (hh.bot.trans_lt hh.start).le hm
    have hu : 0 < p.U := by
      by_contra! hu
      apply h
      apply p.unique_of_sign hp hy 1
      intro v _
      rw [one_mul]
      exact v.all_negative_repels hp hq hl hm.le hu hv.le
    exact ⟨p.all_negative_count hp hq hl hy,.inl ⟨hq,hm,hu,hv⟩⟩
  have hm : a.2 < 1 := by
    by_contra! hb
    have hne := (DoubleParams.mark_away hp hΓ.2.1 hy htr).2
    rcases lt_or_gt_of_ne hne with hK | hK
    swap
    · exact (g.high_secondary_obstruction hp hq hK).2.not_ge hL.le
    rcases lt_or_ge p.V 0 with hv | hv
    · exact g.lower_excludes hp hq hl hv hb hK
    apply h
    apply p.unique_of_sign_confined hp hy (-1)
    intro v hc
    rw [neg_one_mul,neg_pos]
    exact v.lower_inside hc hp hq hL hb hK hv
  obtain ⟨_,hh⟩ := g.low_active hp.1 hm
  have hu := g.U_neg hp.1 hm (hh.stop.trans_le hh.top).le
  have hv : 0 ≤ p.V := by
    by_contra! hv
    apply h
    apply p.unique_of_sign_confined hp hy 1
    intro v _
    rw [one_mul]
    exact v.lower_repels hp hq hl hv hm
  exact ⟨p.large_count hp hq hl hy htr,.inr ⟨hq,hm,hu,hv⟩⟩

/-- Every strong neutral has negative curvature in the time in which
the damping is negative outside the two roots. -/
theorem one_double_neutral {p : DoubleParams} (hp : p.regular)
    (hq : p.q < 0 ∨ 1 < p.q) (hl : p.L < -1/(4*(1+2*p.q)^2))
    {a : Plane} {x : ℝ} (he : p.field.eval a = 0) (hy : 0 < a.2)
    (htr : p.field.trace a ≠ 0) (hx : 0 < x)
    (hh : p.field.FirstHit (markRay a) (launch a x) (launch a x))
    (hn : deriv (rayReturn p.field a) x = 1) :
    iteratedDeriv 2 (rayReturn p.field a) x < 0 := by
  rcases hq with hq | hq
  · have hm : p.K ≤ a.2 := by
      by_contra! hm
      obtain ⟨_,g,hg,hd⟩ := DoubleParams.graph_of_hit hp he hy hx hh
      rw [hd,←Real.exp_zero] at hn
      exact (Real.exp_lt_exp.mpr (g.all_inside hg hp hq hl hm.le)).ne hn
    exact ((DoubleParams.all_negative_test hp hq hl) he hm hx hh hn.ge).2 hn
  have hL := p.L_neg hp hl
  have hu : p.UpperResidueTest :=
    ⟨fun _ g _ => g.lower_repels hp hq hl,fun _ g _ => g.lower_excludes hp hq hl⟩
  have hm : a.2 ≤ 1 := by
    by_contra! hm
    obtain ⟨L,_,hs,hno,hd⟩ := Perko.Chart.hit_loop he hy hx hh
    obtain ⟨s,g,hg,heq⟩ := p.graph_of_upper_confined hp L hy hs he
    have hder : deriv (rayReturn p.field a) x = Real.exp g.exponent := by
      rw [heq,DoubleParams.span_integral_eq s hno]
      exact hd
    have hne := (DoubleParams.mark_away hp he hy htr).2
    rcases lt_or_gt_of_ne hne with hK | hK
    swap
    · exact (g.high_secondary_obstruction hp hq hK).2.not_ge hL.le
    rcases lt_or_ge p.V 0 with hv | hv
    · exact hu.inside _ g hg hv hm.le hK
    rw [hder,←Real.exp_zero] at hn
    exact (Real.exp_lt_exp.mpr (g.lower_inside hg hp hq hL hm.le hK hv)).ne hn
  exact ((DoubleParams.lower_test hp hq hL hu) he hy hm hx hh hn.ge).2 hn

end ChamberInputs
