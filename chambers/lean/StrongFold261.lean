/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import DegreeZeroTests261
import EndpointMotion261

/-! A neutral orbit of the one-direction double-root family implies
    a deformation test up to the weak focus. -/
open Set FourCycles
noncomputable section
namespace ChamberInputs
theorem one_double_position {p : DoubleParams} (hp : p.regular)
    (hq : p.q < 0 ∨ 1 < p.q) (hl : p.L < -1/(4*(1+2*p.q)^2))
    {a : Plane} {x : ℝ} (he : p.field.eval a = 0) (hy : 0 < a.2)
    (htr : p.field.trace a ≠ 0) (hx : 0 < x)
    (hh : p.field.FirstHit (markRay a) (launch a x) (launch a x))
    (hn : deriv (rayReturn p.field a) x = 1) :
    (p.q < 0 ∧ p.K < a.2) ∨ (1 < p.q ∧ a.2 < 1) := by
  rcases hq with hq | hq
  · have hm : p.K ≤ a.2 := by
      by_contra! hm
      obtain ⟨_,g,hg,hd⟩ := DoubleParams.graph_of_hit hp he hy hx hh
      rw [hd,←Real.exp_zero] at hn
      exact (Real.exp_lt_exp.mpr (g.all_inside hg hp hq hl hm.le)).ne hn
    exact .inl ⟨hq,((DoubleParams.all_negative_test hp hq hl) he hm hx hh hn.ge).1⟩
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
  exact .inr ⟨hq,((DoubleParams.lower_test hp hq hL hu) he hy hm hx hh hn.ge).1⟩


open FourCycles.DoubleParams
variable {p : DoubleParams} {a : Plane} {b x : ℝ}

theorem forward_terminal (w : Deformation p a) (hb : 0 ≤ b)
    (h : ∀ t ∈ Icc 0 b, ∀ y > 0, SelfHit (w.f t) a y →
      1 ≤ deriv (rayReturn (w.f t) a) y → t < b ∧
      (deriv (rayReturn (w.f t) a) y = 1 → iteratedDeriv 2 (rayReturn (w.f t) a) y < 0)) :
    w.terminalTest 1 b := by
  constructor
  · simp only [one_mul]
    exact fun t ht y hy hh hn => (h t (Ico_subset_Icc_self ht) y hy hh hn.ge).2 hn
  rintro B y ⟨hy,hh,hd,_⟩
  rw [one_mul] at hh
  rw [one_mul,one_mul,sub_nonneg] at hd
  exact lt_irrefl b (h b ⟨hb,le_rfl⟩ y (B.l.pos.trans hy.1) hh hd).1

theorem one_double_test (hp : p.regular)
    (hq : p.q < 0 ∨ 1 < p.q) (hl : p.L < -1/(4*(1+2*p.q)^2))
    (he : p.field.eval a = 0) (hy : 0 < a.2) (htr : p.field.trace a ≠ 0)
    (hx : 0 < x) (hh : SelfHit p.field a x) (hn : deriv (rayReturn p.field a) x = 1) :
    ∃ w : Deformation p a, ∃ b > 0, w.terminalTest 1 b := by
  rcases one_double_position hp hq hl he hy htr hx hh hn with ⟨hq,hm⟩ | ⟨hq,hm⟩
  · have hb := (p.reach_bound hp hm.le).1
    have hc := rotate_high hp he hm
      (fun _ ht w => all_negative_test (p.twist_regular w hp) hq (p.twist_gap w hp ht hl))
    have h₀ := hc 0 ⟨le_rfl,hb⟩ x hx
    rw [twist_zero] at h₀
    exact ⟨twistMotion p a,_,(h₀ hh hn.ge).1,forward_terminal (twistMotion p a) hb hc⟩
  obtain ⟨L,_,hs,_⟩ := Perko.Chart.hit_loop he hy hx hh
  obtain ⟨_,g,hg,_⟩ := p.graph_of_upper_confined hp L hy hs he
  have h₀ : 1/2 < p.q := by linarith
  have h₁ : Below.floor p < g.l := (div_lt_iff₀ (show 0 < 2*p.q+1 by linarith)).mpr (by
    linarith only [hg.2 h₀])
  let D : Below.Disk p a := ⟨hp,hq,he,hm,h₁.trans g.mark.1⟩
  have H (v : DoubleParams) (hv : v.regular) (eq : v.q=p.q) (eL : v.L=p.L) : Below.HitTest v := by
    have hq' : 1<v.q := eq.symm ▸ hq
    have hl' : v.L < -1/(4*(1+2*v.q)^2) := by rwa [eL,eq]
    intro m e pos le x hx hh hn
    exact lower_test hv hq' (v.L_neg hv hl')
      ⟨fun _ g _ => g.lower_repels hv hq' hl',fun _ g _ => g.lower_excludes hv hq' hl'⟩ e pos le hx hh hn
  have hc := D.criterion ⟨D.time_pos.le,le_rfl⟩ (fun t _ w => H _ (D.regular w) rfl (Below.Disk.score w))
    (fun h => (h rfl).elim)
  exact ⟨radialMotion p a,_,D.time_pos,forward_terminal (radialMotion p a) D.time_pos.le hc⟩

end ChamberInputs
