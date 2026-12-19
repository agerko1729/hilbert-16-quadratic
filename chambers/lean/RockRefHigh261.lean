/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import FourCycles.DoubleCount

/-!
Physical first hits with two positive damping roots at small negative index.
The quantitative high-sink restriction uses one forward return, also
when its projection crosses both damping zeros. The graph comparison
follows the proof of Graph.small_sink_required in FourCycles.SmallUpper
at 6d37592575d94f88fe62dfdfc4c5bff25506a7fd, keeping the sharper
active-pole estimate.
-/

open FourCycles Set FourCycles.DoubleParams

noncomputable section
namespace ChamberNegativeHigh

theorem strict_residues {p : DoubleParams} (z : p.SmallRegion)
    {a : Plane} {r : ℝ} (he : p.field.eval a = 0) (ha : 0 < a.2) (hr : 0 < r)
    (hh : p.field.FirstHit (markRay a) (launch a r) (launch a r)) :
    (a.2 < 1 → 1 < deriv (rayReturn p.field a) r) ∧
    (0 ≤ p.U → 0 ≤ p.V → deriv (rayReturn p.field a) r < 1) ∧
    (p.U ≤ 0 → p.V ≤ 0 → 1 < deriv (rayReturn p.field a) r) := by
  obtain ⟨_,g,_,hg⟩ := graph_of_hit z.hp he ha hr hh
  have ht : deriv (rayReturn p.field a) r < 1 ↔ g.exponent < 0 := by
    rw [hg,←Real.exp_zero,Real.exp_lt_exp]
  have hp : 1 < deriv (rayReturn p.field a) r ↔ 0 < g.exponent := by
    rw [hg,←Real.exp_zero,Real.exp_lt_exp]
  refine ⟨fun h => hp.mpr (g.small_below z.hp z.hQ z.hL h),?_,?_⟩
  · intro hu hv
    have hm : a.2 ≤ p.K := by
      by_contra! hm
      obtain ⟨_,h⟩ := g.high_active z.hp.1 hm
      exact hv.not_gt (g.V_neg z.hp.1 (h.bot.trans_lt h.start).le hm)
    exact ht.mpr (g.small_positive_attracts z.hp z.hq z.hQ z.hL hm hu hv)
  intro hu hv
  rcases lt_or_ge a.2 p.K with h | h
  · exact hp.mpr (g.small_low_repels z.hp z.hQ z.hL h hu hv)
  exact hp.mpr (g.small_high_repels z.hp z.hq z.hQ z.hL (z.hp.1.trans_le h) hu hv)

/-- The product inequality is L + U (k−hK)/(K−1)² + kh b₂/K < 0,
where L=kθ, h=−q and b₂=−V. -/
theorem single_high {p : DoubleParams} (z : p.SmallRegion)
    {a : Plane} {r : ℝ} (he : p.field.eval a = 0) (hm : p.K < a.2) (hr : 0 < r)
    (hh : p.field.FirstHit (markRay a) (launch a r) (launch a r))
    (hn : deriv (rayReturn p.field a) r ≤ 1) :
    0 < p.U ∧ p.V < 0 ∧ p.k < -p.q*p.K ∧
      (p.K*p.L+p.k*p.q*p.V)*(p.K-1)^2 < p.K*(-p.q*p.K-p.k)*p.U := by
  have hp := z.hp
  have hq := z.hQ.trans zero_lt_one
  have hk : 0 < p.k := sub_pos.mpr hq
  have hK : 0 < p.K := zero_lt_one.trans hp.1
  have hD := sub_pos.mpr hp.1
  obtain ⟨_,g,hc,_⟩ := graph_of_hit hp he (hK.trans hm) hr hh
  obtain ⟨_,h⟩ := g.high_active hp.1 hm
  have hv := g.V_neg hp.1 (h.bot.trans_lt h.start).le hm
  have hu : 0 < p.U := by
    by_contra! hu
    exact hn.not_gt ((strict_residues z he (hK.trans hm) hr hh).2.2 hu hv.le)
  obtain ⟨l,hl,n,hn,hF,hgap⟩ := h.force hp
  have hl' : l ∈ Ioo 1 p.K := ⟨h.floor.trans_lt hl.1,hl.2⟩
  have hl₀ := zero_lt_one.trans hl'.1
  have hs : p.S l < p.S n := Real.rpow_lt_rpow hl₀.le (hl.2.trans hn.1) hk
  have heq := p.mean_gap hp hq hl₀ (hl.2.trans hn.1) (p.A_middle hl').ne
    (p.A_high hp.1 hn.1).ne' hF
  have hi := nonpos_of_mul_nonpos_right
    (heq ▸ mul_nonpos_of_nonneg_of_nonpos hk.le (sub_nonpos.mpr hgap)) (sub_pos.mpr hs)
  have hm₁ := (p.poleHigh hp z.hq hl' hn.1).lower hp hq hF
  have hm₂ := p.pole_active hq hl₀ ⟨hl.2,hn.1⟩
  have hbound := (mul_lt_mul_of_pos_left hn.2 (neg_pos.mpr z.hQ)).trans (hc z.hQ)
  have ht : -p.k/(n-p.K) < p.k*p.q/p.K := by
    apply (div_lt_div_iff₀ (sub_pos.mpr hn.1) hK).mpr
    linarith only [mul_lt_mul_of_pos_left hbound hk]
  have hf : p.L+p.U*p.b 1 p.K+p.V*(p.k*p.q/p.K) < 0 := by
    linarith only [hi,mul_lt_mul_of_pos_left hm₁ hu,mul_lt_mul_of_neg_left (hm₂.trans ht) hv]
  have hp2 : 0 < p.K*(p.K-1)^2 := mul_pos hK (sq_pos_of_pos hD)
  have heval :
      (p.L+p.U*p.b 1 p.K+p.V*(p.k*p.q/p.K))*(p.K*(p.K-1)^2)
        = (p.K*p.L+p.k*p.q*p.V)*(p.K-1)^2-p.K*(-p.q*p.K-p.k)*p.U := by
    unfold DoubleParams.b
    field_simp
    ring
  have hprod := mul_neg_of_neg_of_pos hf hp2
  rw [heval,sub_neg] at hprod
  refine ⟨hu,hv,?_,hprod⟩
  have hx := mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hk z.hQ) hv
  have hy := mul_pos (add_pos (mul_pos hK z.hL) hx) (sq_pos_of_pos hD)
  exact sub_pos.mp (pos_of_mul_pos_right (pos_of_mul_pos_left (hy.trans hprod) hu.le) hK.le)

end ChamberNegativeHigh
end
